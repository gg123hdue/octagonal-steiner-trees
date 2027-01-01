import OctSoloVerify

/-! Exact one-block certificate, relative orientation 6, site 2. -/
set_option autoImplicit false
set_option maxHeartbeats 180000000
set_option maxRecDepth 40000
namespace Oct.One

def case62 : Plan :=
  .fork (.far 2) [
    ([0],.leaf [(-1,1),(10,4),(2,-1),(7,-1),(16,4)] [.arm false 5 5 0,.arm false 4 6 0,.arm false 0 7 4,.arm true 5 0 1,.tip 2 0]),
    ([1],.leaf [(16,0),(4,3),(1,1),(5,4)] [.rad false,.arm false 0 7 4,.arm true 1 1 5,.tip 2 1]),
    ([2],.leaf [(-16,32),(1,1),(0,1),(1,2)] [.rad false,.arm false 5 4 0,.arm true 5 2 0,.tip 2 2]),
    ([3],.leaf [(-16,32),(0,1),(1,1),(1,2)] [.rad true,.arm false 5 5 0,.arm true 5 3 0,.tip 2 3]),
    ([4],.fork (.far 5) [
      ([0],.leaf [(6,1),(2,3),(3,2),(4,9),(3,-1)] [.arm false 0 3 5,.arm true 0 4 5,.arm true 0 6 4,.tip 2 4,.tip 5 0]),
      ([1],.leaf [(1,0),(-2,8),(9,2),(17,1),(7,-1)] [.arm false 5 1 1,.arm false 0 3 5,.arm true 0 4 5,.tip 2 4,.tip 5 1]),
      ([2],.leaf [(3,1),(2,1),(3,1),(12,-1),(8,-5)] [.arm false 0 3 5,.arm true 0 4 5,.arm true 0 6 4,.tip 2 4,.tip 5 2]),
      ([3],.leaf [(4,2),(-3,5),(10,4),(14,6),(7,-1)] [.arm false 5 1 1,.arm false 0 3 5,.arm true 0 4 5,.tip 2 4,.tip 5 3]),
      ([4],.leaf [(3,1),(3,1),(7,0),(-1,2)] [.arm false 0 2 5,.arm true 0 4 5,.tip 2 4,.tip 5 4]),
      ([5],.leaf [(64,0),(-1,2),(2,0),(2,0),(-1,2)] [.rad true,.arm false 0 3 5,.arm true 0 4 5,.tip 2 4,.tip 5 5]),
      ([6],.leaf [(32,0),(1,0),(1,0)] [.rad false,.arm false 1 0 5,.tip 5 6]),
      ([7],.leaf [(0,48),(0,1),(2,2),(3,1),(3,1)] [.rad true,.arm false 1 0 5,.arm true 0 6 4,.tip 2 4,.tip 5 7])]),
    ([5],.fork (.far 4) [
      ([0],.leaf [(0,1),(-2,2),(-1,2),(2,0),(1,1)] [.arm false 0 3 5,.arm false 0 7 4,.arm true 5 0 1,.tip 2 5,.tip 4 0]),
      ([1],.leaf [(0,16),(0,1),(0,1)] [.rad false,.arm false 0 7 4,.tip 4 1]),
      ([2],.leaf [(3,11),(7,3),(8,0),(10,14),(-2,7)] [.arm false 0 3 5,.arm true 5 0 1,.arm true 0 4 5,.tip 2 5,.tip 4 2]),
      ([3],.leaf [(3,8),(2,3),(6,2),(12,10),(7,-1)] [.arm false 0 3 5,.arm true 5 0 1,.arm true 0 4 5,.tip 2 5,.tip 4 3]),
      ([4],.leaf [(-16,64),(-1,2),(2,0),(-1,2),(2,0)] [.rad true,.arm false 0 3 5,.arm true 0 4 5,.tip 2 5,.tip 4 4]),
      ([5],.leaf [(3,1),(4,-1),(8,-2),(-1,2)] [.arm false 0 3 5,.arm true 0 5 5,.tip 2 5,.tip 4 5]),
      ([6],.leaf [(-1,2),(-1,2),(4,-1),(4,-1)] [.arm false 0 2 5,.arm true 0 4 5,.tip 2 5,.tip 4 6]),
      ([7],.leaf [(5,-1),(4,-2),(1,5),(6,3),(6,4)] [.arm false 5 1 1,.arm false 5 5 0,.arm true 0 4 5,.tip 2 5,.tip 4 7])]),
    ([6],.leaf [(0,16),(3,2),(9,6),(12,8)] [.rad false,.arm false 1 0 5,.arm true 0 6 4,.tip 2 6]),
    ([7],.leaf [(7,-1),(-1,1),(2,-1),(10,4),(16,4)] [.arm false 5 1 1,.arm true 5 2 0,.arm true 0 6 4,.arm true 4 7 0,.tip 2 7])]

theorem ok62 : verify 6 2 6 init case62 = true := by decide +kernel

end Oct.One
#print axioms Oct.One.ok62
