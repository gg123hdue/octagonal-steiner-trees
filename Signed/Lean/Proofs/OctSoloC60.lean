import OctSoloVerify

/-! Exact one-block certificate, relative orientation 6, site 0. -/
set_option autoImplicit false
set_option maxHeartbeats 180000000
set_option maxRecDepth 40000
namespace Oct.One

def case60 : Plan :=
  .fork (.far 4) [
    ([0],.leaf [(-1,1),(2,2),(2,-1),(7,-1),(8,2)] [.arm false 5 5 0,.arm false 4 6 0,.arm false 0 7 4,.arm true 5 0 1,.tip 4 0]),
    ([1],.leaf [(0,1),(0,1)] [.arm false 0 7 4,.tip 4 1]),
    ([2],.leaf [(0,16),(1,0),(1,0)] [.rad true,.arm true 5 2 0,.tip 4 2]),
    ([3],.leaf [(-1,2),(-1,2)] [.arm true 5 3 0,.tip 4 3]),
    ([4],.fork (.far 5) [
      ([0],.leaf [(2,3),(13,1),(4,2),(4,12),(7,-1)] [.arm false 5 1 1,.arm false 0 3 5,.arm true 0 4 4,.tip 4 4,.tip 5 0]),
      ([1],.fork (.hit false 0) [
        ([0,1,2,3,4,5,6,7],.leaf [(1,0),(2,1),(8,7),(3,0),(4,10)] [.arm false 5 1 1,.arm true 0 6 4,.tip 4 4,.tip 5 1,.arm false 0 15 9]),
        ([8],.leaf [(-1,1),(0,1),(-2,4),(5,0),(16,-6)] [.arm false 5 1 1,.arm true 0 6 4,.tip 4 4,.tip 5 1,.arm false 0 14 5])]),
      ([2],.leaf [(2,3),(2,3),(5,3),(15,3),(10,0)] [.arm false 0 3 5,.arm false 5 5 0,.arm true 0 4 4,.tip 4 4,.tip 5 2]),
      ([3],.leaf [(0,16),(3,2),(3,2),(8,6),(6,4)] [.rad false,.arm false 1 0 5,.arm true 0 6 4,.tip 4 4,.tip 5 3]),
      ([4],.leaf [(1,2),(1,2)] [.arm false 0 2 5,.tip 5 4]),
      ([5],.leaf [(-1,2),(-1,2)] [.arm false 0 3 5,.tip 5 5]),
      ([6],.leaf [(4,-1),(0,2),(1,0),(1,2),(4,-1)] [.arm false 1 0 5,.arm false 0 2 5,.arm true 0 4 4,.tip 4 4,.tip 5 6]),
      ([7],.leaf [(96,16),(3,3),(1,1),(4,2),(4,2)] [.rad false,.arm false 1 0 5,.arm true 0 6 4,.tip 4 4,.tip 5 7])]),
    ([5],.leaf [(-1,2),(-1,2)] [.arm false 0 3 5,.tip 4 5]),
    ([6],.leaf [(32,0),(2,2),(3,2),(5,4)] [.rad true,.arm false 1 0 5,.arm true 0 6 4,.tip 4 6]),
    ([7],.leaf [(0,1),(0,1)] [.arm true 4 7 0,.tip 4 7])]

theorem ok60 : verify 6 0 6 init case60 = true := by decide +kernel

end Oct.One
#print axioms Oct.One.ok60
