#!/usr/bin/env node
// Opens issues for the items of the plan that are released for
// formalization in this repository.
//
//     node .github/atlas-intake.mjs EXPORT_DIR [--dry-run] [--issues FILE]
//     node .github/atlas-intake.mjs --self-test
//
// EXPORT_DIR holds an export of the plan's collection, unpacked, as the
// atlas site gives it: index.json (every item with its metadata),
// items/TAG.md (an item's current text), revisions/TAG@N.md (its revisions)
// and EXPORT.json. The workflow atlas-intake.yml downloads it; a job's
// container has the same files at /atlas.
//
// A person releases an item of the plan for formalization by a mark in its
// metadata, formalization.ready = {statement, revision, repository}: the
// text to formalize is revision `revision` of the item `statement`, and the
// repository to do it in is the one at the address `repository`. The site
// checks only the form of a mark. This script takes the marks that name
// this repository (GITHUB_SERVER_URL/GITHUB_REPOSITORY) and that hold:
//
// - the marked item is not retired;
// - `statement` is the marked item itself or an item that it includes, and
//   is not retired;
// - the export has that revision of the statement;
// - the statement's current text is the text of that revision. (The texts
//   are compared, not the revision numbers: a new title or new metadata
//   makes a new revision with the same text. Only the statement's own text
//   is compared: an item that it includes is not followed.)
//
// A mark that names this repository and does not hold is refused, with a
// warning in the workflow's log that gives the item's tag and the reason,
// unless an issue lists that very release already. Nothing else happens to
// it: the people who keep the plan correct it there.
//
// The script opens an issue for the marks that are new, with one line for
// each, and further issues when they are more than MAX_LINES:
//
//     - `ITEM`: `title` (statement `STATEMENT@REVISION`)
//
// It knows what has an issue by reading such lines, wherever they stand,
// in the issues that github-actions[bot] opened here, open or closed. A
// mark is new unless the last such line for its item names the same
// statement, in a revision with the same text. So a release is taken once,
// and closing its issue without the work skips it. An item whose mark comes
// to name another text gets a line in a new issue, which names the issue
// that took it before. Only a workflow of this repository can open issues
// as github-actions[bot], but everyone in the project can edit them: if a
// line is removed from an issue, the next run takes that release again.
// AGENTS.md has the job on an issue of this workflow remove the line of an
// item that it finds no longer released, so that a later release of the
// same text is taken. With that line gone, an earlier issue's line for the
// item is the last again: if the plan has gone back to the very text of
// that earlier release, the release counts as taken.
//
// While a new mark, its item or its statement changed in the last
// SETTLE_MINUTES minutes, a run opens nothing. So the copies of the plan
// that the jobs read have every release before an issue asks for it, and
// marks that a person sets one after another come in one issue. The issue
// gives the time of the last such change, and the jobs compare it with
// `moment` in their copy's EXPORT.json, the time of the site's latest
// change when the copy was made: a copy with an earlier moment is behind
// the issue. That much is exact: the site takes both times from one clock,
// and an export's moment is never before a change that it contains. The
// converse is not: while the site publishes a change, for a second or so,
// an export can get a later moment and not have the change yet. A server
// replaces such a copy at its next fetch, minutes before the wait above
// ends; and an agent that still met one would take the item's line out,
// so that the next run lists the item again.
//
// The plan is private and this repository is public (AGENTS.md). Of the
// plan, an issue and this script's output carry only tags, revision
// numbers and titles, and the titles only as code, cut to one line without
// control or format characters. A title is not checked beyond that: whoever
// may change an item of the plan may word its title. Everything else in an
// issue is fixed text, or a value of EXPORT.json that is checked here; it
// says nothing of how the library is built, which the repository's
// AGENTS.md does, under *Issues from the plan*.
//
// If ATLAS_SITE and ATLAS_COLLECTION are set, as the workflow sets them, the
// export must be of that collection of that site. It opens issues only in a
// workflow run (GITHUB_ACTIONS=true) and without --dry-run; otherwise it
// prints what it would open. --issues FILE gives the repository's issues as
// a JSON array of {number, body}, instead of asking GitHub; with it, nothing
// is opened either. It is written for Node, without packages, because the
// agents' jobs and CI both have it.
//
// It ends with 0, also when it refused marks or opened nothing, and with 2
// if it could not read the export or reach GitHub. It reads everything
// before it opens anything; if GitHub fails between two issues, the first
// stays and the next run opens the rest.
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';

const TAG = '[0-9A-Za-z]{1,32}';
const IS_TAG = new RegExp(`^${TAG}$`);
// A release in an issue, as line() writes it. It is looked for anywhere in
// the text, so that a line still counts once someone has ticked it, struck
// it out, indented it or written after it.
const RELEASE = new RegExp(
  `\`(${TAG})\`: \`[^\`\\r\\n]*\` \\(statement \`(${TAG})@([1-9][0-9]{0,8})\``, 'g');
const MAX_LINES = 100;      // releases in one issue
const MAX_ISSUES = 5;       // issues that one run opens; the next run goes on
const SETTLE_MINUTES = 10;  // twice the time in which the jobs' copies follow the site
const MAX_BYTES = 256 * 1024 * 1024;
const BOT = 'github-actions[bot]';

class Problem extends Error {}

// Reading the export.

// The text of a plain file of the export, or null if there is none.
function read(dir, name) {
  const file = path.join(dir, name);
  const stat = fs.lstatSync(file, { throwIfNoEntry: false });
  if (!stat || !stat.isFile()) return null;
  if (stat.size > MAX_BYTES) throw new Problem(`${name} is too large`);
  return fs.readFileSync(file, 'utf8');
}

function readJson(dir, name) {
  const text = read(dir, name);
  if (text === null) throw new Problem(`the export has no ${name}`);
  try {
    return JSON.parse(text);
  } catch {
    throw new Problem(`${name} is not JSON`);
  }
}

// An item's file is a header between two lines `---`, an empty line, and
// the text. The header differs between items/ and revisions/; the text is
// what a mark approves.
function textOf(file) {
  if (file === null || !file.startsWith('---\n')) return null;
  const end = file.indexOf('\n---\n', 3);
  if (end < 0) return null;
  return file.slice(end + 5).replace(/^\n/, '');
}

// The text of a revision of an item, or null if the export does not have it.
function revisionText(dir, statement, revision) {
  return textOf(read(dir, `revisions/${statement}@${revision}.md`));
}

function isObject(value) {
  return typeof value === 'object' && value !== null && !Array.isArray(value);
}

// Addresses of one repository: without regard to case, a final slash or
// `.git`.
function sameRepository(a, b) {
  const plain = s => s.trim().replace(/\/+$/, '').replace(/\.git$/, '').toLowerCase();
  return plain(a) === plain(b);
}

// A title as one line that fits in a code span: no control, format or
// line-separating characters, and no backtick.
function plainTitle(title) {
  let s = typeof title === 'string' ? title : '';
  s = s.replace(/[\p{Cc}\p{Cf}\p{Zl}\p{Zp}]/gu, ' ').replace(/`/g, "'");
  s = s.replace(/\s+/g, ' ').trim();
  const chars = Array.from(s);
  if (chars.length > 160) s = chars.slice(0, 159).join('').trimEnd() + '…';
  return s || '(no title)';
}

// What the export says of itself, checked: these go into issues.
function exportInfo(dir, env = {}) {
  const info = readJson(dir, 'EXPORT.json');
  if (!isObject(info)) throw new Problem('EXPORT.json is not an object');
  const { identifier, collection, site, moment } = info;
  if (typeof identifier !== 'string' || !/^[0-9A-Za-z-]{1,80}$/.test(identifier)) {
    throw new Problem('EXPORT.json names no identifier');
  }
  if (typeof collection !== 'string' || !/^\/[0-9A-Za-z/._~-]{0,200}$/.test(collection)) {
    throw new Problem('EXPORT.json names no collection');
  }
  if (typeof site !== 'string' || !/^https:\/\/[0-9A-Za-z.-]{1,200}(:[0-9]{1,5})?$/.test(site)) {
    throw new Problem('EXPORT.json names no site');
  }
  if (typeof moment !== 'string' || !Number.isFinite(Date.parse(moment))) {
    throw new Problem('EXPORT.json names no moment');
  }
  if (env.ATLAS_SITE && env.ATLAS_SITE !== site) throw new Problem('the export is not of the site ATLAS_SITE');
  if (env.ATLAS_COLLECTION && env.ATLAS_COLLECTION !== collection) {
    throw new Problem('the export is not of the collection ATLAS_COLLECTION');
  }
  return { identifier, collection, site, moment: Date.parse(moment) };
}

// The marks of the export that name `repository`: those that hold, as
// releases {item, title, statement, revision, at}, `at` being the time of
// the last change to the item or to its statement, and those that do not,
// as {item, statement, revision, why}. `elsewhere` counts the marks that
// name another repository or none. `moment` is the export's own time.
function readMarks(dir, repository, now, moment) {
  const index = readJson(dir, 'index.json');
  if (!isObject(index) || index.format !== 1 || !Array.isArray(index.items)) {
    throw new Problem('index.json is not the index of an export in format 1');
  }
  const items = new Map();
  for (const item of index.items) {
    if (isObject(item) && typeof item.tag === 'string' && IS_TAG.test(item.tag)) items.set(item.tag, item);
  }
  // When an item and its statement last changed; NaN if the export does not say.
  const changed = (...both) => Math.max(...both.map(i => (typeof i.revisedAt === 'string' ? Date.parse(i.revisedAt) : NaN)));
  const releases = [];
  const refused = [];
  let elsewhere = 0;
  for (const [tag, item] of items) {
    const ready = isObject(item.metadata) && isObject(item.metadata.formalization)
      ? item.metadata.formalization.ready : undefined;
    if (ready === undefined) continue;
    if (!isObject(ready) || typeof ready.repository !== 'string' || !sameRepository(ready.repository, repository)) {
      elsewhere++;
      continue;
    }
    const { statement, revision } = ready;
    const why = (() => {
      if (item.retired) return 'the item is retired';
      if (typeof statement !== 'string' || !items.has(statement)) return 'it names a statement that the plan does not have';
      const contents = Array.isArray(item.contents) ? item.contents : [];
      if (statement !== tag && !contents.includes(statement)) return 'it names a statement that is not the item\'s own';
      const stated = items.get(statement);
      if (stated.retired) return 'it names a retired statement';
      if (!Number.isSafeInteger(revision) || revision < 1 || revision > 999999999) return 'it names no revision';
      const listed = Array.isArray(stated.revisions) && stated.revisions.some(r => isObject(r) && r.revision === revision);
      const approved = revisionText(dir, statement, revision);
      if (!listed || approved === null) return 'it names a revision that the export does not have';
      const current = textOf(read(dir, `items/${statement}.md`));
      if (current === null) return 'the current text of the statement cannot be read';
      if (current !== approved) return 'the statement has changed since the revision that it names';
      // The time decides when the issue is opened and what it tells the
      // jobs, so a mark without one, or with one that has not come, is not
      // taken; nor with one after the export's moment, which no copy of
      // the plan could then reach.
      const at = changed(item, stated);
      if (!Number.isFinite(at)) return 'the export does not say when the item and its statement last changed';
      if (at > now + SETTLE_MINUTES * 60000) return 'the export dates the last change of the item or its statement in the future';
      if (at > moment) return 'the export dates the last change of the item or its statement after its own moment';
      return null;
    })();
    if (why) refused.push({ item: tag, statement, revision, why });
    else releases.push({ item: tag, title: plainTitle(item.title), statement, revision, at: changed(item, items.get(statement)) });
  }
  const byTag = (a, b) => (a.item < b.item ? -1 : a.item > b.item ? 1 : 0);
  return { releases: releases.sort(byTag), refused: refused.sort(byTag), elsewhere, items: items.size };
}

// The issues.

// For each item, the release that the last line for it names, with the
// issue's number: the issues in their order, and the lines in theirs.
function readTaken(issues) {
  const last = new Map();
  for (const issue of [...issues].sort((a, b) => a.number - b.number)) {
    if (typeof issue.body !== 'string') continue;
    for (const m of issue.body.matchAll(RELEASE)) {
      last.set(m[1], { statement: m[2], revision: Number(m[3]), number: issue.number });
    }
  }
  return last;
}

function line(release, before) {
  const took = before ? `; #${before.number} took \`${before.statement}@${before.revision}\`` : '';
  return `- \`${release.item}\`: \`${release.title}\` (statement \`${release.statement}@${release.revision}\`${took})`;
}

// The issue for some releases. Everything in it is fixed text, a checked
// value, or a title as code.
function issueFor(releases, taken, info) {
  const n = releases.length;
  const title = n === 1
    ? `Formalize an item of the plan: \`${releases[0].item}\``
    : `Formalize ${n} items of the plan: \`${releases[0].item}\` to \`${releases[n - 1].item}\``;
  const lines = releases.map(r => line(r, taken.get(r.item)));
  const again = releases.some(r => taken.has(r.item));
  const changed = new Date(Math.max(...releases.map(r => r.at))).toISOString();
  const body = `The plan releases the items below for formalization in this repository: each has a mark \`formalization.ready\` in its metadata that names this repository and one revision of its statement. Formalize them as \`AGENTS.md\` says under *Issues from the plan*. The plan is private and this repository is public, so this issue gives only tags, titles and revision numbers. Read the items in your container, in the copy of the plan at \`/atlas\`.

${lines.join('\n')}

In a line "ITEM: title (statement STATEMENT@N)", \`/atlas/items/ITEM.md\` is the item, and \`/atlas/revisions/STATEMENT@N.md\` is the released text of its statement, the text to formalize.${again ? ' Where a line names an issue that took the item before, the library may have the item as that release stated it: bring it to the text released now.' : ''}

The list was read from the export \`${info.identifier}\` of the collection \`${info.collection}\` at ${info.site}. The items of the list, their marks and their statements last changed at \`${changed}\`. If \`moment\` in \`/atlas/EXPORT.json\` is earlier than that, or the file is not there, your copy of the plan is behind this issue: change nothing, and say so here.

The workflow reads the lines of the list to know which releases have an issue, and lists a release again only when it has no line. So the lines stay as they are, except that the job on this issue takes out the line of an item that is no longer released, as \`AGENTS.md\` says. Closing this issue without the work skips the items whose lines it has.

Opened by the atlas-intake workflow.
`;
  return { title, body };
}

// The issues that this run opens, given what readTaken found. A release is
// new unless the last line for its item names its statement in a revision
// with the same text. The new releases go into issues in the order of their
// tags, MAX_LINES to an issue, MAX_ISSUES at most; but while one of them
// changed less than SETTLE_MINUTES minutes before `now`, the run opens
// nothing.
function plan(dir, releases, taken, info, now) {
  const fresh = releases.filter(r => {
    const before = taken.get(r.item);
    if (!before || before.statement !== r.statement) return true;
    if (before.revision === r.revision) return false;
    const text = revisionText(dir, before.statement, before.revision);
    return text === null || text !== revisionText(dir, r.statement, r.revision);
  });
  const waiting = fresh.filter(r => now - r.at < SETTLE_MINUTES * 60000).length;
  const open = [];
  for (let i = 0; !waiting && i < fresh.length && open.length < MAX_ISSUES; i += MAX_LINES) {
    open.push(issueFor(fresh.slice(i, i + MAX_LINES), taken, info));
  }
  return { fresh: fresh.length, waiting, left: waiting ? 0 : Math.max(0, fresh.length - MAX_ISSUES * MAX_LINES), open };
}

// GitHub.

async function github(method, url, token, body) {
  let response;
  try {
    response = await fetch(url, {
      method,
      headers: {
        Accept: 'application/vnd.github+json',
        Authorization: `Bearer ${token}`,
        'X-GitHub-Api-Version': '2022-11-28',
        'User-Agent': 'atlas-intake',
        ...(body ? { 'Content-Type': 'application/json' } : {}),
      },
      body: body ? JSON.stringify(body) : undefined,
    });
  } catch {
    throw new Problem(`GitHub could not be reached for ${method} ${new URL(url).pathname}`);
  }
  if (!response.ok) throw new Problem(`GitHub answered ${response.status} to ${method} ${new URL(url).pathname}`);
  return response;
}

async function answer(response) {
  try {
    return await response.json();
  } catch {
    throw new Problem('GitHub did not answer with JSON');
  }
}

// Every issue that github-actions[bot] opened in the repository, open or
// closed. Anyone can open an issue in a public repository; only a workflow
// of the repository opens them under this name.
async function botIssues(api, repository, token) {
  const issues = [];
  let url = `${api}/repos/${repository}/issues?creator=${encodeURIComponent(BOT)}&state=all&per_page=100`;
  for (let page = 0; url; page++) {
    if (page > 1000) throw new Problem('GitHub lists more pages of issues than this reads');
    const response = await github('GET', url, token);
    const list = await answer(response);
    if (!Array.isArray(list)) throw new Problem('GitHub did not answer with a list of issues');
    for (const issue of list) {
      if (!isObject(issue) || issue.pull_request || !isObject(issue.user)) continue;
      if (issue.user.login !== BOT || issue.user.type !== 'Bot') continue;
      issues.push({ number: issue.number, body: issue.body });
    }
    const next = /<([^<>]+)>;\s*rel="next"/.exec(response.headers.get('link') ?? '');
    url = next ? next[1] : null;
    if (url && !url.startsWith(`${api}/`)) throw new Problem('GitHub named a next page elsewhere');
  }
  return issues;
}

async function main(argv) {
  const args = argv.filter(a => !a.startsWith('--'));
  const dryRun = argv.includes('--dry-run');
  const at = argv.indexOf('--issues');
  const issuesFile = at >= 0 ? argv[at + 1] : null;
  if (issuesFile) args.splice(args.indexOf(issuesFile), 1);
  const unknown = argv.some(a => a.startsWith('--') && a !== '--dry-run' && a !== '--issues');
  if (args.length !== 1 || (at >= 0 && !issuesFile) || unknown) {
    console.error('usage: node .github/atlas-intake.mjs EXPORT_DIR [--dry-run] [--issues FILE] | --self-test');
    return 2;
  }
  const dir = args[0];
  const repository = process.env.GITHUB_REPOSITORY ?? '';
  if (!/^[0-9A-Za-z_.-]+\/[0-9A-Za-z_.-]+$/.test(repository)) throw new Problem('GITHUB_REPOSITORY does not name a repository');
  const server = process.env.GITHUB_SERVER_URL || 'https://github.com';
  const api = process.env.GITHUB_API_URL || 'https://api.github.com';
  const token = process.env.GH_TOKEN || process.env.GITHUB_TOKEN || '';
  const address = `${server}/${repository}`;

  const info = exportInfo(dir, process.env);
  const now = Date.now();
  const marks = readMarks(dir, address, now, info.moment);
  console.log(`export ${info.identifier} of ${info.collection}: ${marks.items} items; ` +
    `${marks.releases.length + marks.refused.length} marks name ${address}, ${marks.elsewhere} name another repository or none`);

  let issues;
  if (issuesFile) {
    try {
      issues = JSON.parse(fs.readFileSync(issuesFile, 'utf8'));
    } catch {
      throw new Problem(`${issuesFile} cannot be read as JSON`);
    }
    if (!Array.isArray(issues)) throw new Problem(`${issuesFile} is not a list of issues`);
  } else {
    if (!token) throw new Problem('no token for GitHub in GH_TOKEN');
    issues = await botIssues(api, repository, token);
  }
  const taken = readTaken(issues);
  // A refused mark whose release an issue lists was taken while it held:
  // the library has its issue, and the rest is the plan's keepers' matter.
  let listed = 0;
  for (const r of marks.refused) {
    const before = taken.get(r.item);
    if (before && before.statement === r.statement && before.revision === r.revision) listed++;
    else console.log(`::warning::the mark on ${r.item} is refused: ${r.why}`);
  }
  if (listed) console.log(`${listed} marks no longer hold and are in an issue from when they did`);
  const todo = plan(dir, marks.releases, taken, info, now);
  console.log(`${marks.releases.length} marks hold; ${marks.releases.length - todo.fresh} have an issue, ${todo.fresh} do not`);
  if (todo.waiting) {
    console.log(`${todo.waiting} of those changed in the last ${SETTLE_MINUTES} minutes: this run opens nothing, a later one opens them together`);
  }
  const write = !dryRun && !issuesFile && process.env.GITHUB_ACTIONS === 'true';
  for (const issue of todo.open) {
    if (write) {
      const made = await answer(await github('POST', `${api}/repos/${repository}/issues`, token, issue));
      console.log(`opened #${made.number}: ${issue.title}`);
    } else {
      console.log(`\nwould open: ${issue.title}\n\n${issue.body}`);
    }
  }
  if (todo.left) console.log(`${todo.left} releases are left for the next run`);
  return 0;
}

// The self-test: a small export in a temporary folder.

function selfTest() {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'atlas-intake-'));
  let failures = 0;
  const check = (name, ok) => {
    if (!ok) {
      failures++;
      console.error(`self-test failed: ${name}`);
    }
  };
  try {
    fs.mkdirSync(path.join(dir, 'items'));
    fs.mkdirSync(path.join(dir, 'revisions'));
    const here = 'https://github.com/Owner/Library';
    const now = Date.parse('2026-06-01T12:00:00Z');
    const items = [];
    const put = (tag, title, texts, more = {}) => {
      // texts: the text of each revision, the last being the current one.
      texts.forEach((text, i) => fs.writeFileSync(path.join(dir, `revisions/${tag}@${i + 1}.md`),
        `---\ntag: "${tag}"\nrevision: ${i + 1}\n---\n\n${text}`));
      fs.writeFileSync(path.join(dir, `items/${tag}.md`),
        `---\ntag: "${tag}"\nrevision: ${texts.length}\ncollection: "/c"\n---\n\n${texts[texts.length - 1]}`);
      items.push({
        tag, title, retired: null, metadata: null, contents: [], revisedAt: '2026-06-01T10:00:00Z',
        revisions: texts.map((_, i) => ({ revision: i + 1 })), ...more,
      });
    };
    const ready = (statement, revision, repository = here) =>
      ({ metadata: { formalization: { ready: { statement, revision, repository } } } });
    const hidden = String.fromCodePoint(0x202e) + String.fromCodePoint(0x200b);
    put('S0001', 'One — statement', ['text']);
    put('R0001', 'One', ['![[S0001]]'], { contents: ['S0001'], ...ready('S0001', 1) });
    put('S0002', 'Two — statement', ['old', 'new']);
    put('R0002', 'Two', ['![[S0002]]'], { contents: ['S0002'], ...ready('S0002', 1) });       // changed since
    put('S0003', 'Three — statement', ['same', 'same', 'other', 'same']);
    put('R0003', `Three \`x\`\n@some${hidden}one`, ['![[S0003]]'], { contents: ['S0003'], ...ready('S0003', 1) });
    put('R0004', 'Four', ['own text'], ready('R0004', 1));                                      // its own statement
    put('R0005', 'Five', ['t'], ready('S0001', 1));                                             // not its own
    put('R0006', 'Six', ['t'], ready('ZZZZZ', 1));                                              // no such item
    put('R0007', 'Seven', ['t'], ready('R0007', 7));                                            // no such revision
    put('R0008', 'Eight', ['t'], ready('R0008', 1, 'https://github.com/Owner/Other'));          // elsewhere
    put('R0009', 'Nine', ['t'], { ...ready('R0009', 1), retired: '2026-01-01T00:00:00Z' });     // retired
    put('R0010', 'Ten', ['t'], ready('R0010', 1, 'https://github.com/owner/library.git/'));     // same repository
    put('R0011', 'Eleven', ['t'], { metadata: { formalization: { ready: 'yes' } } });           // no mark
    put('R0012', 'Twelve', ['t'], ready('R0012', '1'));                                         // revision as text
    put('S0013', 'Thirteen — statement', ['t'], { revisedAt: '2026-06-01T11:55:00Z' });            // just changed
    put('R0013', 'Thirteen', ['![[S0013]]'], { contents: ['S0013'], ...ready('S0013', 1) });
    put('R0014', 'Fourteen', ['t'], { ...ready('R0014', 1), revisedAt: undefined });             // no time
    put('R0015', 'Fifteen', ['t'], { ...ready('R0015', 1), revisedAt: '2026-06-02T12:00:00Z' }); // a time to come
    put('R0016', 'Sixteen', ['t'], { ...ready('R0016', 1), revisedAt: '2026-06-01T11:59:30Z' }); // after the export's moment
    fs.writeFileSync(path.join(dir, 'index.json'), JSON.stringify({ format: 1, items }));
    const exportJson = {
      identifier: '20260601T115900Z-0123456789abcdef', collection: '/c', site: 'https://atlas.example.org',
      moment: '2026-06-01T11:59:00.000Z',
    };
    fs.writeFileSync(path.join(dir, 'EXPORT.json'), JSON.stringify(exportJson));

    const info = exportInfo(dir, { ATLAS_SITE: 'https://atlas.example.org', ATLAS_COLLECTION: '/c' });
    const marks = readMarks(dir, here, now, info.moment);
    check('the marks that hold', marks.releases.map(r => r.item).join() === 'R0001,R0003,R0004,R0010,R0013');
    check('the marks refused', marks.refused.map(r => r.item).join() === 'R0002,R0005,R0006,R0007,R0009,R0012,R0014,R0015,R0016');
    check('a changed statement', marks.refused[0].why.includes('has changed') &&
      marks.refused[0].statement === 'S0002' && marks.refused[0].revision === 1);
    check('a mark without a time, one from the future, one after the export', marks.refused[6].why.includes('does not say when') &&
      marks.refused[7].why.includes('in the future') && marks.refused[8].why.includes('after its own moment'));
    check('marks elsewhere', marks.elsewhere === 2);
    check('a title as code', marks.releases[1].title === "Three 'x' @some one");
    check('the time of a release is its statement\'s too', marks.releases[4].at === Date.parse('2026-06-01T11:55:00Z'));

    // A release that changed five minutes ago holds every issue back.
    const taken = issues => readTaken(issues);
    const early = plan(dir, marks.releases, taken([]), info, now);
    check('nothing while a new release has just changed', early.open.length === 0 && early.fresh === 5 && early.waiting === 1);
    const settled = marks.releases.slice(0, 4);
    const none = plan(dir, settled, taken([]), info, now);
    check('one issue for all', none.open.length === 1 && none.fresh === 4 && none.left === 0 && none.waiting === 0);
    check('its title', none.open[0].title === 'Formalize 4 items of the plan: `R0001` to `R0010`');
    const body = none.open[0].body;
    check('its lines are read back', readTaken([{ number: 7, body }]).size === 4 &&
      body.includes('\n- `R0001`: `One` (statement `S0001@1`)\n'));
    check('no text of the plan in it', !body.includes('own text') && !body.includes('![['));
    check('the time of its last change', body.includes('last changed at `2026-06-01T10:00:00.000Z`. If `moment`'));
    const late = plan(dir, marks.releases, taken([]), info, now + 3600000);
    check('all of them an hour later', late.open.length === 1 && late.waiting === 0 &&
      late.open[0].body.includes('- `R0013`: `Thirteen` (statement `S0013@1`)') &&
      late.open[0].body.includes('last changed at `2026-06-01T11:55:00.000Z`'));
    const line13 = { number: 2, body: '- `R0013`: `Thirteen` (statement `S0013@1`)' };
    check('a release with an issue holds nothing back', plan(dir, marks.releases, taken([line13]), info, now).open.length === 1);

    check('nothing twice', plan(dir, settled, taken([{ number: 7, body: body.replace(/\n/g, '\r\n') }, { number: 3, body: null }]), info, now).open.length === 0);
    const edited = body.replace('- `R0001`:', '- [x] `R0001`:').replace('- `R0003`: ', '  * ~~`R0003`: ')
      .replace('(statement `R0004@1`)', '(statement `R0004@1`)  left out, see below');
    check('edited lines still count', edited !== body && plan(dir, settled, taken([{ number: 7, body: edited }]), info, now).open.length === 0);
    const without = [{ number: 7, body: body.split('\n').filter(l => !l.startsWith('- `R0004`')).join('\n') }];
    const one = plan(dir, settled, taken(without), info, now);
    check('a release without a line is taken', one.open.length === 1 &&
      one.open[0].title === 'Formalize an item of the plan: `R0004`');

    const line3 = n => ({ number: 5 + n, body: `- \`R0003\`: \`Three\` (statement \`S0003@${n}\`)` });
    check('another revision with the same text is not new', plan(dir, settled, taken([...without, line3(2)]), info, now).fresh === 1);
    const moved = plan(dir, settled, taken([...without, line3(2), line3(3)]), info, now);
    check('a release set back after another text is new', moved.fresh === 2 &&
      moved.open[0].body.includes('- `R0003`: `Three \'x\' @some one` (statement `S0003@1`; #8 took `S0003@3`)') &&
      moved.open[0].body.includes('took the item before'));
    check('a line in other words is not a release', readTaken([{ number: 1, body: '- `R0001`: One (statement `S0001@1`)' }]).size === 0);
    check('the fixed text of an issue is not a release', readTaken([{ number: 1, body: body.split('\n').filter(l => !l.startsWith('- `')).join('\n') }]).size === 0);

    const many = Array.from({ length: MAX_LINES * MAX_ISSUES + 3 }, (_, i) =>
      ({ item: `T${String(i).padStart(4, '0')}`, title: 'T', statement: 'S0001', revision: 1, at: now - 3600000 }));
    const big = plan(dir, many, taken([]), info, now);
    check('many releases', big.open.length === MAX_ISSUES && big.left === 3 &&
      big.open.every(i => i.body.length < 60000 && i.title.length < 200));

    const refuses = (json, env) => {
      fs.writeFileSync(path.join(dir, 'EXPORT.json'), JSON.stringify(json));
      try {
        exportInfo(dir, env);
      } catch (e) {
        return e instanceof Problem;
      }
      return false;
    };
    check('an identifier with a space', refuses({ ...exportJson, identifier: 'a b' }, {}));
    check('no moment', refuses({ ...exportJson, moment: undefined }, {}) && refuses({ ...exportJson, moment: 'soon' }, {}));
    check('another site', refuses(exportJson, { ATLAS_SITE: 'https://other.example.org' }));
    check('another collection', refuses(exportJson, { ATLAS_COLLECTION: '/d' }));
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
  console.log(failures ? `self-test: ${failures} failed` : 'self-test: passed');
  return failures ? 1 : 0;
}

const argv = process.argv.slice(2);
try {
  process.exitCode = argv.includes('--self-test') ? selfTest() : await main(argv);
} catch (error) {
  if (!(error instanceof Problem)) throw error;
  console.error(`atlas-intake: ${error.message}`);
  process.exitCode = 2;
}
