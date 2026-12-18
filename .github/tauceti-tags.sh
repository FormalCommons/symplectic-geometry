#!/usr/bin/env bash
# Prints Tau Ceti's snapshot tags, the tags of its repository whose names
# begin with main- (they have the form main-YYYY-MM-DD, which the callers
# check), as `git ls-remote --tags` lists them: a line for each tag
# object, and, since the tags are annotated, a line with ^{} after the name
# for the commit that the tag names. Tau Ceti's docs/toolchain-tags.md, under
# *Which commits to pin*, says what such a tag is.
#
# Two places read the tags, and both through this script, so that they read
# them the same way: the setup check of ci.yml, which lets a move of Tau Ceti
# go only to a commit that one of these tags names, and tauceti-release.yml,
# which opens the issue for a move to the newest of them.
#
# The listing gets three tries, ten seconds apart, of 60 seconds each. If
# none works, the script says so on standard error and ends with 1, having
# printed nothing; the caller gives the error. A listing without any such
# tag is printed as it is, empty, and ends with 0: what that means is the
# caller's to say.
set -uo pipefail
for try in 1 2 3; do
  if tags=$(timeout -k 10 60 git ls-remote --tags https://github.com/TauCetiProject/TauCeti 'refs/tags/main-*'); then
    [ -z "$tags" ] || printf '%s\n' "$tags" || exit 1
    exit 0
  fi
  echo "listing Tau Ceti's tags failed (try $try of 3)" >&2
  [ "$try" = 3 ] || sleep 10
done
exit 1
