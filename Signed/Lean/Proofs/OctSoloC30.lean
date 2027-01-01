import OctSoloVerify

/-! Exact one-block certificate, relative orientation 3, site 0. -/
set_option autoImplicit false
set_option maxHeartbeats 180000000
set_option maxRecDepth 40000
namespace Oct.One

def case30 : Plan :=
  .fork (.far 4) [
    ([0],.leaf [(3,2),(4,-2),(-2,5),(4,-2),(3,7)] [.arm false 4 6 5,.arm false 4 12 5,.arm true 0 0 1,.arm true 0 9 5,.tip 4 0]),
    ([1],.fork (.far 5) [
      ([0],.leaf [(1,1),(0,4),(2,0),(0,4),(3,1)] [.arm false 4 6 5,.arm false 0 7 5,.arm true 0 0 1,.tip 4 1,.tip 5 0]),
      ([1],.leaf [(1,2),(1,2)] [.arm false 0 7 5,.tip 5 1]),
      ([2],.leaf [(-32,80),(2,1),(0,2),(3,1),(3,1)] [.rad true,.arm false 4 6 5,.arm true 0 0 1,.tip 4 1,.tip 5 2]),
      ([3],.leaf [(2,0),(5,-3),(6,2),(1,9),(10,3)] [.arm false 4 4 1,.arm true 0 0 1,.arm true 0 8 1,.tip 4 1,.tip 5 3]),
      ([4],.fork (.hit false 4) [
        ([0,1,2,4,5,6,7,8],.leaf [(22,-4),(8,-2),(-1,12),(-6,9),(3,0)] [.arm false 0 3 4,.arm true 0 9 5,.tip 4 1,.tip 5 4,.arm false 4 4 3]),
        ([3],.leaf [(-1,5),(6,1),(4,-1),(1,0),(0,2)] [.arm false 0 3 4,.tip 4 1,.tip 5 4,.arm false 4 6 1,.arm false 4 13 1])]),
      ([5],.leaf [(-1,2),(-1,2)] [.arm false 0 3 4,.tip 5 5]),
      ([6],.leaf [(10,2),(3,0),(2,4),(5,9),(6,0)] [.arm false 0 3 4,.arm false 5 5 1,.arm true 0 9 5,.tip 4 1,.tip 5 6]),
      ([7],.leaf [(-3,3),(6,-2),(0,4),(13,-4),(16,-4)] [.arm false 5 5 1,.arm true 0 9 5,.arm true 5 13 0,.tip 4 1,.tip 5 7])]),
    ([2],.leaf [(0,1),(0,1)] [.arm true 4 2 0,.tip 4 2]),
    ([3],.leaf [(-1,2),(-1,2)] [.arm true 4 3 0,.tip 4 3]),
    ([4],.leaf [(0,1),(0,1)] [.arm false 0 2 4,.tip 4 4]),
    ([5],.leaf [(-1,2),(-1,2)] [.arm false 0 3 4,.tip 4 5]),
    ([6],.leaf [(0,16),(3,2),(3,2),(6,4)] [.rad false,.arm false 1 0 0,.arm true 5 6 4,.tip 4 6]),
    ([7],.leaf [(0,16),(1,0),(1,0)] [.rad true,.arm true 5 7 0,.tip 4 7])]

theorem ok30 : verify 3 0 6 init case30 = true := by decide +kernel

end Oct.One
#print axioms Oct.One.ok30
