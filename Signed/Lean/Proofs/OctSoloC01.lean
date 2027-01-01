import OctSoloVerify

/-! Exact one-block certificate, relative orientation 0, site 1. -/
set_option autoImplicit false
set_option maxHeartbeats 180000000
set_option maxRecDepth 40000
namespace Oct.One

def case01 : Plan :=
  .fork (.far 1) [
    ([0],.leaf [(0,1),(0,1)] [.arm true 1 0 1,.tip 1 0]),
    ([1],.leaf [(1,0),(1,0),(2,0)] [.arm false 0 7 0,.arm true 5 1 5,.tip 1 1]),
    ([2],.leaf [(1,0),(1,0)] [.arm true 0 2 0,.tip 1 2]),
    ([3],.leaf [(1,0),(0,2),(1,2)] [.arm false 5 5 5,.arm true 0 3 0,.tip 1 3]),
    ([4],.leaf [(1,0),(1,0)] [.arm false 0 2 0,.tip 1 4]),
    ([5],.leaf [(0,2),(1,0),(1,2)] [.arm false 0 3 0,.arm true 5 5 5,.tip 1 5]),
    ([6],.leaf [(0,1),(0,1)] [.arm false 1 0 1,.tip 1 6]),
    ([7],.leaf [(1,0),(1,0),(2,0)] [.arm false 5 1 5,.arm true 0 7 0,.tip 1 7])]

theorem ok01 : verify 0 1 6 init case01 = true := by decide +kernel

end Oct.One
#print axioms Oct.One.ok01
