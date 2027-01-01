import OctSoloVerify

/-! Exact one-block certificate, relative orientation 2, site 1. -/
set_option autoImplicit false
set_option maxHeartbeats 180000000
set_option maxRecDepth 40000
namespace Oct.One

def case21 : Plan :=
  .fork (.far 2) [
    ([0],.leaf [(32,0),(1,0),(1,0)] [.rad true,.arm true 0 0 1,.tip 2 0]),
    ([1],.leaf [(-1,2),(-1,2),(-2,4)] [.arm false 0 7 4,.arm true 0 1 5,.tip 2 1]),
    ([2],.leaf [(16,0),(1,0),(1,0)] [.rad true,.arm true 0 2 0,.tip 2 2]),
    ([3],.leaf [(1,0),(3,-2),(4,-1),(3,-2),(1,2)] [.arm false 5 5 1,.arm true 0 2 0,.arm true 4 3 0,.arm true 4 7 0,.tip 2 3]),
    ([4],.fork (.far 0) [
      ([0],.leaf [(5,11),(-4,4),(-1,7),(18,9),(6,4)] [.arm false 0 3 4,.arm true 5 4 5,.arm true 5 6 4,.tip 2 4,.tip 0 0]),
      ([1],.leaf [(10,1),(1,0),(10,-4),(4,6),(3,2)] [.arm false 0 3 4,.arm true 5 6 4,.arm true 5 12 4,.tip 2 4,.tip 0 1]),
      ([2],.leaf [(-1,2),(-1,4),(0,2),(0,9),(4,8)] [.arm false 5 5 1,.arm true 0 0 1,.arm true 5 6 4,.tip 2 4,.tip 0 2]),
      ([3],.leaf [(16,32),(-1,2),(0,1),(1,2),(4,0)] [.rad true,.arm false 5 1 0,.arm true 5 6 4,.tip 2 4,.tip 0 3]),
      ([4],.leaf [(1,0),(1,0)] [.arm false 0 2 0,.tip 0 4]),
      ([5],.leaf [(3,2),(-2,2),(1,1),(0,2),(2,3)] [.arm false 0 3 4,.arm false 0 15 0,.arm true 5 4 5,.tip 2 4,.tip 0 5]),
      ([6],.leaf [(1,0),(1,0)] [.arm false 1 0 0,.tip 0 6]),
      ([7],.leaf [(8,1),(-1,2),(0,1),(2,4),(1,6)] [.arm false 1 0 0,.arm false 5 1 0,.arm true 5 6 4,.tip 2 4,.tip 0 7])]),
    ([5],.leaf [(32,0),(4,3),(1,1),(5,4)] [.rad false,.arm false 0 3 4,.arm true 1 5 5,.tip 2 5]),
    ([6],.fork (.far 0) [
      ([0],.leaf [(-1,2),(-1,2),(1,2),(8,0),(7,-2)] [.arm false 0 3 4,.arm false 5 5 1,.arm true 5 6 4,.tip 2 6,.tip 0 0]),
      ([1],.leaf [(9,-1),(13,-8),(11,-3),(7,4),(14,-4)] [.arm false 0 3 4,.arm false 5 5 1,.arm true 5 6 4,.tip 2 6,.tip 0 1]),
      ([2],.leaf [(0,2),(-3,4),(12,-6),(8,2),(7,1)] [.arm false 5 5 1,.arm true 4 7 0,.arm true 5 13 0,.tip 2 6,.tip 0 2]),
      ([3],.leaf [(32,0),(1,1),(1,1),(2,1),(2,1)] [.rad true,.arm false 5 1 0,.arm true 4 7 0,.tip 2 6,.tip 0 3]),
      ([4],.leaf [(1,0),(1,0)] [.arm false 0 2 0,.tip 0 4]),
      ([5],.leaf [(0,14),(2,-1),(4,0),(11,0),(7,8)] [.arm false 0 15 0,.arm true 5 6 4,.arm true 5 12 4,.tip 2 6,.tip 0 5]),
      ([6],.leaf [(1,0),(1,0)] [.arm false 1 0 0,.tip 0 6]),
      ([7],.leaf [(1,1),(-1,2),(0,1),(1,2),(-1,2)] [.arm false 1 0 0,.arm false 5 1 0,.arm true 5 6 4,.tip 2 6,.tip 0 7])]),
    ([7],.leaf [(-1,2),(-1,2),(-2,4)] [.arm false 5 1 0,.arm true 4 7 0,.tip 2 7])]

theorem ok21 : verify 2 1 6 init case21 = true := by decide +kernel

end Oct.One
#print axioms Oct.One.ok21
