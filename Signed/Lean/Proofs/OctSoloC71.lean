import OctSoloVerify

/-! Exact one-block certificate, relative orientation 7, site 1. -/
set_option autoImplicit false
set_option maxHeartbeats 180000000
set_option maxRecDepth 40000
namespace Oct.One

def case71 : Plan :=
  .fork (.far 5) [
    ([0],.leaf [(1,2),(1,2)] [.arm true 5 0 1,.tip 5 0]),
    ([1],.fork (.far 4) [
      ([0],.leaf [(0,1),(4,0),(-1,2),(-1,2),(4,1)] [.arm false 4 6 0,.arm true 5 0 1,.arm true 5 1 5,.tip 5 1,.tip 4 0]),
      ([1],.leaf [(1,0),(1,0),(2,0)] [.arm false 0 7 0,.arm true 5 1 5,.tip 4 1]),
      ([2],.leaf [(0,1),(1,0),(1,0)] [.arm true 5 0 1,.tip 5 1,.tip 4 2]),
      ([3],.leaf [(1,1),(13,3),(0,4),(2,11),(14,2)] [.arm false 5 5 1,.arm true 5 0 1,.arm true 0 13 0,.tip 5 1,.tip 4 3]),
      ([4],.leaf [(4,-1),(1,0),(-1,2),(0,2)] [.arm false 0 3 4,.arm true 0 4 5,.tip 5 1,.tip 4 4]),
      ([5],.leaf [(0,1),(1,0),(1,0),(0,1)] [.arm false 0 3 4,.arm true 5 1 5,.tip 5 1,.tip 4 5]),
      ([6],.leaf [(11,2),(-4,4),(1,6),(2,11),(14,6)] [.arm false 0 3 4,.arm false 5 10 5,.arm true 0 6 4,.tip 5 1,.tip 4 6]),
      ([7],.leaf [(1,1),(-1,1),(0,4),(0,4),(2,7)] [.arm false 5 5 1,.arm true 5 0 1,.arm true 0 13 0,.tip 5 1,.tip 4 7])]),
    ([2],.leaf [(-1,2),(-1,2)] [.arm true 5 2 0,.tip 5 2]),
    ([3],.leaf [(0,32),(1,0),(-2,2),(-1,2)] [.rad false,.arm false 5 5 1,.arm true 4 3 0,.tip 5 3]),
    ([4],.leaf [(-1,2),(-1,2)] [.arm false 0 2 5,.tip 5 4]),
    ([5],.fork (.far 4) [
      ([0],.leaf [(1,0),(2,-1),(2,0),(-1,2),(0,2)] [.arm false 0 7 0,.arm true 5 1 5,.arm true 5 9 5,.tip 5 5,.tip 4 0]),
      ([1],.leaf [(4,1),(1,2),(4,1),(1,2)] [.arm false 0 3 4,.arm true 5 1 5,.tip 5 5,.tip 4 1]),
      ([2],.leaf [(1,0),(1,0),(0,1)] [.arm true 5 0 1,.tip 5 5,.tip 4 2]),
      ([3],.leaf [(1,1),(2,2),(0,4),(11,1),(14,2)] [.arm false 5 5 1,.arm true 5 0 1,.arm true 0 13 0,.tip 5 5,.tip 4 3]),
      ([4],.leaf [(4,-1),(1,0),(4,-1),(1,0)] [.arm false 0 3 4,.arm true 0 4 5,.tip 5 5,.tip 4 4]),
      ([5],.leaf [(0,16),(1,0),(1,0)] [.rad false,.arm false 0 3 4,.tip 4 5]),
      ([6],.leaf [(0,1),(-1,2),(1,0),(0,2),(2,0)] [.arm false 0 2 5,.arm false 0 3 4,.arm true 0 6 4,.tip 5 5,.tip 4 6]),
      ([7],.leaf [(-2,4),(-2,4),(0,3),(9,-1),(3,6)] [.arm false 0 2 5,.arm false 5 10 5,.arm true 0 6 4,.tip 5 5,.tip 4 7])]),
    ([6],.leaf [(1,2),(1,2)] [.arm false 1 0 5,.tip 5 6]),
    ([7],.leaf [(64,0),(1,0),(1,0),(2,0)] [.rad true,.arm false 5 1 5,.arm true 0 7 0,.tip 5 7])]

theorem ok71 : verify 7 1 6 init case71 = true := by decide +kernel

end Oct.One
#print axioms Oct.One.ok71
