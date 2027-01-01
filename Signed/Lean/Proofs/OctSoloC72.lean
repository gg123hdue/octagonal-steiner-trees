import OctSoloVerify

/-! Exact one-block certificate, relative orientation 7, site 2. -/
set_option autoImplicit false
set_option maxHeartbeats 180000000
set_option maxRecDepth 40000
namespace Oct.One

def case72 : Plan :=
  .fork (.far 2) [
    ([0],.fork (.far 0) [
      ([0],.leaf [(2,0),(2,-1),(3,-1),(1,0)] [.arm false 4 6 0,.arm true 5 0 1,.tip 2 0,.tip 0 0]),
      ([1],.leaf [(5,-2),(4,0),(1,0),(2,0),(8,-2)] [.arm false 0 7 0,.arm false 0 13 0,.arm true 5 1 5,.tip 2 0,.tip 0 1]),
      ([2],.leaf [(32,160),(3,1),(3,1),(6,2)] [.rad true,.arm false 5 4 0,.arm true 5 2 0,.tip 0 2]),
      ([3],.leaf [(-32,64),(3,1),(3,1),(2,3),(2,3)] [.rad true,.arm false 5 4 0,.arm true 5 2 0,.tip 2 0,.tip 0 3]),
      ([4],.leaf [(14,-6),(9,-4),(-2,2),(11,0),(0,5)] [.arm false 0 14 0,.arm true 5 0 1,.arm true 5 9 5,.tip 2 0,.tip 0 4]),
      ([5],.leaf [(11,2),(1,0),(0,4),(4,8),(4,6)] [.arm false 0 7 0,.arm true 5 1 5,.arm true 5 9 5,.tip 2 0,.tip 0 5]),
      ([6],.leaf [(0,1),(-4,4),(-2,4),(-1,7),(-1,4)] [.arm false 5 5 1,.arm false 0 14 0,.arm true 5 0 1,.tip 2 0,.tip 0 6]),
      ([7],.leaf [(-1,3),(1,1),(2,1),(2,6),(8,0)] [.arm false 5 5 1,.arm true 5 0 1,.arm true 5 2 0,.tip 2 0,.tip 0 7])]),
    ([1],.leaf [(3,0),(1,0),(4,0)] [.arm false 0 7 0,.arm true 5 1 5,.tip 2 1]),
    ([2],.leaf [(1,5),(1,5),(2,10)] [.arm false 5 4 0,.arm true 5 2 0,.tip 2 2]),
    ([3],.fork (.far 1) [
      ([0],.leaf [(-32,64),(3,1),(3,1),(2,3),(2,3)] [.rad true,.arm false 5 4 0,.arm true 5 2 0,.tip 2 3,.tip 1 0]),
      ([1],.leaf [(-1,1),(2,0),(3,0),(6,0),(0,4)] [.arm false 5 4 0,.arm false 5 11 1,.arm true 5 0 1,.tip 2 3,.tip 1 1]),
      ([2],.leaf [(32,160),(3,1),(3,1),(6,2)] [.rad true,.arm false 5 4 0,.arm true 5 2 0,.tip 1 2]),
      ([3],.leaf [(-2,2),(0,1),(-1,2),(-1,1)] [.arm false 5 5 1,.arm true 4 3 0,.tip 2 3,.tip 1 3]),
      ([4],.leaf [(11,-7),(4,-2),(4,2),(11,-2),(8,-1)] [.arm false 5 5 1,.arm true 5 0 1,.arm true 0 13 0,.tip 2 3,.tip 1 4]),
      ([5],.leaf [(3,-1),(1,1),(0,2),(3,3),(-1,4)] [.arm false 5 5 1,.arm true 5 0 1,.arm true 0 13 0,.tip 2 3,.tip 1 5]),
      ([6],.leaf [(-6,6),(5,2),(12,-8),(-2,7),(7,0)] [.arm false 5 10 5,.arm true 0 7 0,.arm true 0 13 0,.tip 2 3,.tip 1 6]),
      ([7],.leaf [(1,1),(0,2),(3,-1),(0,2),(4,0)] [.arm false 5 1 5,.arm true 4 3 0,.arm true 0 7 0,.tip 2 3,.tip 1 7])]),
    ([4],.leaf [(1,5),(1,5),(2,10)] [.arm false 0 2 5,.arm true 0 4 5,.tip 2 4]),
    ([5],.leaf [(0,16),(0,1),(-1,1),(-1,2)] [.rad false,.arm false 0 3 4,.arm true 1 5 5,.tip 2 5]),
    ([6],.leaf [(0,16),(-1,1),(0,1),(-1,2)] [.rad true,.arm false 1 0 5,.arm true 0 6 4,.tip 2 6]),
    ([7],.leaf [(1,0),(3,0),(4,0)] [.arm false 5 1 5,.arm true 0 7 0,.tip 2 7])]

theorem ok72 : verify 7 2 6 init case72 = true := by decide +kernel

end Oct.One
#print axioms Oct.One.ok72
