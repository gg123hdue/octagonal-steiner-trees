import OctSoloVerify

/-! Exact one-block certificate, relative orientation 2, site 2. -/
set_option autoImplicit false
set_option maxHeartbeats 180000000
set_option maxRecDepth 40000
namespace Oct.One

def case22 : Plan :=
  .fork (.far 4) [
    ([0],.leaf [(3,-2),(4,-1),(3,-2),(1,0),(1,2)] [.arm false 5 4 5,.arm false 4 6 5,.arm false 0 7 4,.arm true 0 0 1,.tip 4 0]),
    ([1],.leaf [(-16,32),(-1,2),(-1,2)] [.rad false,.arm false 0 7 4,.tip 4 1]),
    ([2],.leaf [(-1,2),(-1,2),(-2,4)] [.arm false 5 4 5,.arm true 0 2 0,.tip 4 2]),
    ([3],.fork (.far 3) [
      ([0],.leaf [(3,-1),(-2,4),(4,2),(2,5),(3,3)] [.arm false 5 4 5,.arm false 5 11 5,.arm true 0 2 0,.tip 4 3,.tip 3 0]),
      ([1],.leaf [(5,-1),(-1,5),(3,-2),(1,6),(14,-4)] [.arm false 5 5 1,.arm true 0 0 1,.arm true 5 6 4,.tip 4 3,.tip 3 1]),
      ([2],.leaf [(-32,64),(3,0),(1,0),(4,0)] [.rad false,.arm false 5 4 5,.arm true 0 2 0,.tip 3 2]),
      ([3],.leaf [(64,0),(0,1),(1,1),(1,2)] [.rad true,.arm false 5 5 1,.arm true 4 3 0,.tip 3 3]),
      ([4],.leaf [(3,-1),(5,-3),(1,4),(-1,6),(14,-4)] [.arm false 5 5 1,.arm true 0 0 1,.arm true 5 6 4,.tip 4 3,.tip 3 4]),
      ([5],.leaf [(-1,2),(1,1),(1,1),(6,0),(7,-2)] [.arm false 5 5 1,.arm true 0 0 1,.arm true 5 6 4,.tip 4 3,.tip 3 5]),
      ([6],.leaf [(3,-1),(7,-2),(0,2),(-2,5),(-2,6)] [.arm false 5 1 0,.arm true 4 7 0,.arm true 5 13 0,.tip 4 3,.tip 3 6]),
      ([7],.leaf [(-64,128),(2,0),(5,1),(1,0),(6,1)] [.rad true,.arm false 5 10 1,.arm true 4 7 0,.tip 4 3,.tip 3 7])]),
    ([4],.leaf [(-1,2),(-1,2),(-2,4)] [.arm false 0 2 0,.arm true 5 4 5,.tip 4 4]),
    ([5],.leaf [(0,32),(0,1),(0,1)] [.rad false,.arm false 0 3 4,.tip 4 5]),
    ([6],.leaf [(32,0),(1,1),(4,3),(5,4)] [.rad true,.arm false 1 0 0,.arm true 5 6 4,.tip 4 6]),
    ([7],.fork (.far 3) [
      ([0],.leaf [(14,-6),(-8,7),(3,2),(4,6),(-3,14)] [.arm false 5 11 5,.arm true 0 0 1,.arm true 0 2 0,.tip 4 7,.tip 3 0]),
      ([1],.leaf [(9,-4),(-2,4),(7,0),(12,1),(20,-8)] [.arm false 5 5 1,.arm true 0 0 1,.arm true 5 6 4,.tip 4 7,.tip 3 1]),
      ([2],.leaf [(1,4),(-8,7),(-13,16),(20,-6),(12,1)] [.arm false 5 5 1,.arm true 0 2 0,.arm true 4 3 0,.tip 4 7,.tip 3 2]),
      ([3],.leaf [(32,96),(4,4),(7,6),(2,2),(9,8)] [.rad true,.arm false 5 10 1,.arm true 4 3 0,.tip 4 7,.tip 3 3]),
      ([4],.leaf [(3,1),(-14,10),(5,13),(14,5),(8,6)] [.arm false 5 1 0,.arm false 5 10 1,.arm true 5 6 4,.tip 4 7,.tip 3 4]),
      ([5],.leaf [(-2,2),(-1,1),(2,1),(0,3),(5,-2)] [.arm false 5 5 1,.arm true 0 0 1,.arm true 5 6 4,.tip 4 7,.tip 3 5]),
      ([6],.leaf [(0,16),(0,1),(1,1),(1,2)] [.rad false,.arm false 1 0 0,.arm true 5 6 4,.tip 3 6]),
      ([7],.leaf [(-1,2),(-3,6),(-2,4),(-2,4)] [.arm false 5 1 0,.arm true 4 7 0,.tip 4 7,.tip 3 7])])]

theorem ok22 : verify 2 2 6 init case22 = true := by decide +kernel

end Oct.One
#print axioms Oct.One.ok22
