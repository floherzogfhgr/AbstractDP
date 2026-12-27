#!/usr/bin/env bash
# Create the GitHub repository for this project and push to it.
#
# Prerequisite (done once, by the repository owner, in a terminal):
#     brew install gh
#     gh auth login -s workflow          # HTTPS, "login with a web browser"
#
# usage: scripts/publish_github.sh <repo-name> [--public]
#   default visibility is PRIVATE; make it public later with
#     gh repo edit <owner>/<repo-name> --visibility public --accept-visibility-change-consequences
#
# The script refuses to run if the hygiene check fails or the working tree is dirty.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"
NAME="${1:?usage: scripts/publish_github.sh <repo-name> [--public]}"
VIS="--private"; [[ "${2:-}" == "--public" ]] && VIS="--public"
command -v gh >/dev/null || { echo "gh (GitHub CLI) is not installed: brew install gh"; exit 1; }
gh auth status >/dev/null 2>&1 || { echo "not logged in: run  gh auth login -s workflow"; exit 1; }
[[ -z "$(git status --porcelain)" ]] || { echo "working tree is not clean; commit first"; exit 1; }
[[ "$(git branch --show-current)" == "main" ]] || { echo "switch to branch main first"; exit 1; }
scripts/hygiene.sh || { echo "hygiene check failed; not publishing"; exit 1; }
echo "Creating $VIS repository '$NAME' and pushing branch main ..."
gh repo create "$NAME" $VIS --source . --remote origin --push \
  --description "Lean 4 machinery for abstract dynamic programming (Bertsekas form), with an assumption audit and a method for AI-assisted formalization"
echo "Done. CI status:  gh run list --limit 3"
