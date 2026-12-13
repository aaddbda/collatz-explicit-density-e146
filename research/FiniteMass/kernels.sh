#!/usr/bin/env bash
# Compatibility entry point for a new run.
exec bash "$(dirname "$0")/kernels_fresh.sh" "$@"
