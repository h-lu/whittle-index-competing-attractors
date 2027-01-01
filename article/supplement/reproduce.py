"""Run all exact finite checks and compare the result with the saved data."""

import argparse
import json
import sys
from pathlib import Path

if not __debug__:
    raise SystemExit("Run without -O so that all assertions are enabled.")

import finite_arm
import moments
import operations
import recovery
import tables
import three


def run():
    return {
        "format": "competing-attractors-1",
        "scope": "Finite algebra and implementation checks, no population-limit claim.",
        "short_memory_arm": finite_arm.run(),
        "eight_age_covariance": moments.run(),
        "gates": operations.run(),
        "tables": tables.run(),
        "three_state": three.run(),
        "recovery": recovery.run(),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--print-json", action="store_true",
                        help="print fresh JSON to stdout instead of comparing to results.json")
    args = parser.parse_args()
    if sys.version_info < (3, 10):
        raise SystemExit("Use Python 3.10 or newer.")
    report = json.dumps(run(), sort_keys=True, indent=2) + "\n"
    if args.print_json:
        sys.stdout.write(report)
        return
    reference = Path(__file__).resolve().with_name("results.json")
    if report != reference.read_text(encoding="utf-8"):
        raise SystemExit("Computed results differ from results.json. Use --print-json to inspect.")
    print("All finite checks passed. The exact report matches results.json.")


if __name__ == "__main__":
    main()
