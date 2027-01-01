import OctSoloVerify

/-! Exact one-block certificate, relative orientation 6, site 1. -/
set_option autoImplicit false
set_option maxHeartbeats 180000000
set_option maxRecDepth 40000
namespace Oct.One

def case61 : Plan :=
  .fork (.far 5) [
    ([0],.leaf [(1,0),(1,0)] [.arm true 5 0 1,.tip 5 0]),
    ([1],.leaf [(7,-1),(2,-1),(2,2),(-1,1),(8,2)] [.arm false 0 7 4,.arm true 5 0 1,.arm true 1 1 5,.arm true 0 4 5,.tip 5 1]),
    ([2],.leaf [(1,2),(1,2)] [.arm true 5 2 0,.tip 5 2]),
    ([3],.fork (.far 3) [
      ([0],.leaf [(16,0),(0,1),(1,0),(1,0)] [.rad true,.arm true 5 2 0,.tip 5 3,.tip 3 0]),
      ([1],.leaf [(-1,2),(2,5),(2,0),(9,2),(0,5)] [.arm false 5 5 0,.arm true 5 2 0,.arm true 0 4 5,.tip 5 3,.tip 3 1]),
      ([2],.leaf [(128,-32),(0,1),(1,1),(1,2)] [.rad false,.arm false 5 4 0,.arm true 5 2 0,.tip 3 2]),
      ([3],.leaf [(3,1),(4,6),(1,5),(6,2)] [.arm false 5 5 0,.arm true 5 3 0,.tip 5 3,.tip 3 3]),
      ([4],.leaf [(3,1),(-3,5),(4,2),(7,3),(7,-1)] [.arm false 5 5 0,.arm true 5 2 0,.arm true 0 6 4,.tip 5 3,.tip 3 4]),
      ([5],.leaf [(1,5),(12,4),(4,6),(19,9),(14,-2)] [.arm false 5 5 0,.arm true 5 2 0,.arm true 0 6 4,.tip 5 3,.tip 3 5]),
      ([6],.leaf [(3,5),(0,4),(7,-3),(2,5),(2,9)] [.arm false 5 1 1,.arm true 0 6 4,.arm true 4 7 0,.tip 5 3,.tip 3 6]),
      ([7],.leaf [(1,1),(2,-1),(3,1),(3,0),(3,1)] [.arm false 5 5 0,.arm true 5 3 0,.arm true 4 7 0,.tip 5 3,.tip 3 7])]),
    ([4],.leaf [(1,2),(1,2)] [.arm false 0 2 5,.tip 5 4]),
    ([5],.leaf [(-32,64),(0,2),(1,0),(1,2)] [.rad true,.arm false 0 3 5,.arm true 0 5 5,.tip 5 5]),
    ([6],.leaf [(1,0),(1,0)] [.arm false 1 0 5,.tip 5 6]),
    ([7],.leaf [(0,16),(3,2),(3,2),(6,4)] [.rad true,.arm false 5 1 1,.arm true 4 7 0,.tip 5 7])]

theorem ok61 : verify 6 1 6 init case61 = true := by decide +kernel

end Oct.One
#print axioms Oct.One.ok61
