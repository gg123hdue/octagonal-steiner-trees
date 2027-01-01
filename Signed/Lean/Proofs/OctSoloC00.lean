import OctSoloVerify

/-! Exact one-block certificate, relative orientation 0, site 0. -/
set_option autoImplicit false
set_option maxHeartbeats 180000000
set_option maxRecDepth 40000
namespace Oct.One

def case00 : Plan :=
  .fork (.far 0) [
    ([0],.leaf [(1,0),(-2,2),(-1,2)] [.arm false 4 6 4,.arm true 1 0 1,.tip 0 0]),
    ([1],.leaf [(1,0),(1,0)] [.arm false 0 7 0,.tip 0 1]),
    ([2],.leaf [(1,0),(1,0)] [.arm true 0 2 0,.tip 0 2]),
    ([3],.leaf [(1,0),(1,0)] [.arm true 0 3 0,.tip 0 3]),
    ([4],.leaf [(1,0),(1,0)] [.arm false 0 2 0,.tip 0 4]),
    ([5],.leaf [(1,0),(1,0)] [.arm false 0 3 0,.tip 0 5]),
    ([6],.leaf [(-2,2),(1,0),(-1,2)] [.arm false 1 0 1,.arm true 4 6 4,.tip 0 6]),
    ([7],.leaf [(1,0),(1,0)] [.arm true 0 7 0,.tip 0 7])]

theorem ok00 : verify 0 0 6 init case00 = true := by decide +kernel

end Oct.One
#print axioms Oct.One.ok00
