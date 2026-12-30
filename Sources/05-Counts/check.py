"""Run the integer proofs, followed by independent geometric examples."""
if not __debug__:raise SystemExit("Enable assertions")

import arrays
import strips
import examples

if __name__=="__main__":
    arrays.main()
    strips.main()
    examples.main()
    print("ALL CHECKS PASSED")
