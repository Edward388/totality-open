#!/bin/sh
# Download the build of main (.lake/build) for this checkout, so that `lake build` only compiles your own
# files. Run it from the repository root after cloning (and after `git pull`).
# The cache is used only when your checkout is exactly a commit of main that has a cache and your Lean
# version is the one pinned in lean-toolchain; otherwise nothing is downloaded and the script says why.
# Pull request checks never use this cache.
set -eu
REPO=Edward388/totality-open
[ -f lakefile.toml ] && [ -f lean-toolchain ] || { echo "run this from the repository root (the folder with lakefile.toml)"; exit 1; }
ver=$(sed 's/.*://' lean-toolchain | tr -d '[:space:]')
sha=$(git rev-parse HEAD)
short=$(printf '%s' "$sha" | cut -c1-12)
have=$(lean --version 2>/dev/null | sed -n 's/^Lean (version \([0-9][^,]*\),.*/v\1/p')
if [ -z "$have" ]; then
  echo "lean is not on your PATH: install elan first (see GETTING_STARTED.md)"; exit 1
fi
if [ "$have" != "$ver" ]; then
  echo "your Lean is $have but lean-toolchain pins $ver: no cache downloaded (run 'elan toolchain install $ver' or open a new terminal in this folder)"; exit 1
fi
if [ -n "$(git status --porcelain --untracked-files=no)" ]; then
  echo "note: you have uncommitted changes; the cache is for commit $short and your changed files will be rebuilt"
fi
tag="cache-$ver-$short"
url="https://github.com/$REPO/releases/download/$tag/lake-build.tar.gz"
tmp=$(mktemp)
if ! curl -fsSL -o "$tmp" "$url"; then
  rm -f "$tmp"
  echo "no cache for commit $short with Lean $ver (the newest five commits of main have one)."
  echo "available caches:"
  curl -fsSL "https://api.github.com/repos/$REPO/releases?per_page=20" 2>/dev/null |
    sed -n 's/.*"tag_name": *"\(cache-[^"]*\)".*/  \1/p' || true
  echo "update with 'git pull' (or check out one of these commits), then run this again; or just run 'lake build'."
  exit 1
fi
rm -rf .lake/build
mkdir -p .lake
tar xzf "$tmp" -C .
rm -f "$tmp"
echo "cache for main $short (Lean $ver) unpacked into .lake/build; now run: lake build"
