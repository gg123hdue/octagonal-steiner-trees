import OctSoloVerify

/-! Exact one-block certificate, relative orientation 1, site 1. -/
set_option autoImplicit false
set_option maxHeartbeats 180000000
set_option maxRecDepth 40000
namespace Oct.One

def case11 : Plan :=
  .fork (.far 0) [
    ([0],.leaf [(1,0),(1,0)] [.arm true 1 0 1,.tip 0 0]),
    ([1],.leaf [(32,0),(3,2),(2,2),(5,4)] [.rad false,.arm false 0 7 4,.arm true 1 1 5,.tip 0 1]),
    ([2],.leaf [(1,0),(1,0)] [.arm true 0 2 0,.tip 0 2]),
    ([3],.fork (.far 1) [
      ([0],.leaf [(0,1),(1,0),(1,0)] [.arm true 0 2 0,.tip 0 3,.tip 1 0]),
      ([1],.leaf [(-2,4),(8,2),(3,0),(3,7),(6,0)] [.arm false 5 10 5,.arm true 0 2 0,.arm true 5 4 5,.tip 0 3,.tip 1 1]),
      ([2],.leaf [(0,16),(1,0),(1,0)] [.rad true,.arm true 0 2 0,.tip 1 2]),
      ([3],.leaf [(1,0),(0,2),(-1,2),(2,0)] [.arm false 5 5 5,.arm true 0 3 0,.tip 0 3,.tip 1 3]),
      ([4],.leaf [(-2,4),(2,0),(0,1),(3,2),(3,2)] [.arm false 5 10 5,.arm true 5 4 5,.arm true 4 6 4,.tip 0 3,.tip 1 4]),
      ([5],.leaf [(-2,4),(2,2),(3,0),(3,4),(0,3)] [.arm false 5 10 5,.arm true 0 2 0,.arm true 5 4 5,.tip 0 3,.tip 1 5]),
      ([6],.leaf [(4,0),(2,1),(12,-8),(-3,6),(3,2)] [.arm false 5 1 1,.arm true 4 7 0,.arm true 4 13 0,.tip 0 3,.tip 1 6]),
      ([7],.leaf [(-2,4),(12,-5),(2,0),(11,-3),(1,2)] [.arm false 5 10 5,.arm true 0 3 0,.arm true 4 7 0,.tip 0 3,.tip 1 7])]),
    ([4],.leaf [(1,0),(1,0)] [.arm false 0 2 0,.tip 0 4]),
    ([5],.leaf [(0,16),(1,0),(1,0)] [.rad false,.arm false 0 3 0,.tip 0 5]),
    ([6],.leaf [(1,0),(1,0)] [.arm false 1 0 1,.tip 0 6]),
    ([7],.leaf [(-2,5),(4,-2),(3,2),(4,-2),(3,7)] [.arm false 5 1 1,.arm false 5 10 5,.arm true 4 7 0,.arm true 4 13 0,.tip 0 7])]

theorem ok11 : verify 1 1 6 init case11 = true := by decide +kernel

end Oct.One
#print axioms Oct.One.ok11
