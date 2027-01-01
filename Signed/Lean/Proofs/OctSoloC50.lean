import OctSoloVerify

/-! Exact one-block certificate, relative orientation 5, site 0. -/
set_option autoImplicit false
set_option maxHeartbeats 180000000
set_option maxRecDepth 40000
namespace Oct.One

def case50 : Plan :=
  .fork (.far 5) [
    ([0],.leaf [(3,1),(-2,4),(3,1),(-2,4),(8,5)] [.arm false 4 6 4,.arm false 4 12 0,.arm true 1 0 1,.arm true 1 9 5,.tip 5 0]),
    ([1],.leaf [(-1,2),(-1,2)] [.arm false 0 7 4,.tip 5 1]),
    ([2],.leaf [(1,0),(1,0)] [.arm true 5 2 0,.tip 5 2]),
    ([3],.leaf [(1,2),(1,2)] [.arm true 5 3 0,.tip 5 3]),
    ([4],.leaf [(1,0),(1,0)] [.arm false 0 2 5,.tip 5 4]),
    ([5],.leaf [(1,2),(1,2)] [.arm false 0 3 5,.tip 5 5]),
    ([6],.leaf [(64,-16),(2,2),(3,2),(5,4)] [.rad true,.arm false 1 0 1,.arm true 4 6 4,.tip 5 6]),
    ([7],.leaf [(-1,2),(-1,2)] [.arm true 4 7 0,.tip 5 7])]

theorem ok50 : verify 5 0 6 init case50 = true := by decide +kernel

end Oct.One
#print axioms Oct.One.ok50
