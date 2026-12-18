# Source this from zsh or bash to use the workspace-local Lean toolchain.
if [ -n "${ZSH_VERSION:-}" ]; then
  project_c_source="${(%):-%x}"
else
  project_c_source="${BASH_SOURCE[0]}"
fi
project_c_tools="$(cd "$(dirname "$project_c_source")/../.lean-tools" && pwd)" || return 1
export ELAN_HOME="$project_c_tools/elan"
export MATHLIB_CACHE_DIR="$project_c_tools/mathlib-cache"
case ":$PATH:" in
  *":$ELAN_HOME/bin:"*) ;;
  *) export PATH="$ELAN_HOME/bin:$PATH" ;;
esac
unset project_c_tools project_c_source
