import OctSoloVerify

/-! Exact one-block certificate, relative orientation 4, site 1. -/
set_option autoImplicit false
set_option maxHeartbeats 180000000
set_option maxRecDepth 40000
namespace Oct.One

def case41 : Plan :=
  .fork (.far 1) [
    ([0],.leaf [(1,0),(1,0)] [.arm true 0 0 1,.tip 1 0]),
    ([1],.fork (.far 3) [
      ([0],.leaf [(8,-2),(2,2),(3,1),(7,0),(6,1)] [.arm false 0 13 5,.arm true 0 0 1,.arm true 0 1 5,.tip 1 1,.tip 3 0]),
      ([1],.leaf [(0,1),(0,1),(1,0),(-1,2)] [.arm false 0 7 5,.arm true 0 1 5,.tip 1 1,.tip 3 1]),
      ([2],.leaf [(0,16),(2,1),(1,1),(1,1)] [.rad true,.arm true 0 0 1,.tip 1 1,.tip 3 2]),
      ([3],.leaf [(-3,3),(-1,1),(1,6),(6,4),(2,3)] [.arm false 5 11 0,.arm true 5 7 0,.arm true 0 9 5,.tip 1 1,.tip 3 3]),
      ([4],.leaf [(2,2),(1,0),(-2,2),(2,0),(3,1)] [.arm false 0 15 5,.arm true 0 1 5,.arm true 5 13 0,.tip 1 1,.tip 3 4]),
      ([5],.leaf [(4,-1),(-1,2),(-1,2),(4,-1)] [.arm false 0 3 5,.arm true 0 1 5,.tip 1 1,.tip 3 5]),
      ([6],.leaf [(0,2),(7,5),(15,-2),(-1,6),(14,4)] [.arm false 5 11 0,.arm false 0 15 5,.arm true 5 13 0,.tip 1 1,.tip 3 6]),
      ([7],.leaf [(0,2),(3,-2),(5,1),(2,1),(7,2)] [.arm false 5 11 0,.arm false 0 15 5,.arm true 5 13 0,.tip 1 1,.tip 3 7])]),
    ([2],.leaf [(0,1),(0,1)] [.arm true 1 2 0,.tip 1 2]),
    ([3],.leaf [(-32,64),(1,0),(0,2),(1,2)] [.rad true,.arm false 5 5 0,.arm true 5 3 0,.tip 1 3]),
    ([4],.leaf [(0,1),(0,1)] [.arm false 0 2 1,.tip 1 4]),
    ([5],.fork (.far 3) [
      ([0],.leaf [(1,4),(1,4),(8,1),(8,1)] [.arm false 0 7 5,.arm true 0 1 5,.tip 1 5,.tip 3 0]),
      ([1],.leaf [(0,16),(1,0),(1,0),(2,0)] [.rad true,.arm false 0 7 5,.arm true 0 1 5,.tip 3 1]),
      ([2],.leaf [(32,0),(1,1),(1,1),(2,1)] [.rad true,.arm true 0 0 1,.tip 1 5,.tip 3 2]),
      ([3],.leaf [(3,0),(3,1),(0,4),(11,4),(14,4)] [.arm false 5 11 0,.arm true 0 9 5,.arm true 5 13 0,.tip 1 5,.tip 3 3]),
      ([4],.fork (.hit false 0) [
        ([0,1,2,3,4,5,6,7],.leaf [(1,0),(2,-1),(-4,5),(-3,6),(-4,8)] [.arm true 4 4 5,.arm true 4 6 4,.tip 1 5,.tip 3 4,.arm false 0 15 3]),
        ([8],.leaf [(0,16),(1,1),(1,1)] [.rad true,.tip 3 4,.arm false 0 2 5])]),
      ([5],.leaf [(0,2),(1,0),(3,-2),(-2,4)] [.arm false 0 3 5,.arm true 0 5 5,.tip 1 5,.tip 3 5]),
      ([6],.leaf [(-1,9),(-2,2),(-1,4),(3,4),(6,1)] [.arm false 0 15 5,.arm true 0 9 5,.arm true 5 13 0,.tip 1 5,.tip 3 6]),
      ([7],.leaf [(4,-2),(-5,6),(-3,5),(2,2),(-1,5)] [.arm false 5 11 0,.arm false 0 15 5,.arm true 5 13 0,.tip 1 5,.tip 3 7])]),
    ([6],.leaf [(1,0),(1,0)] [.arm false 1 0 0,.tip 1 6]),
    ([7],.leaf [(64,-16),(1,0),(1,0),(2,0)] [.rad true,.arm false 5 1 0,.arm true 5 7 0,.tip 1 7])]

theorem ok41 : verify 4 1 6 init case41 = true := by decide +kernel

end Oct.One
#print axioms Oct.One.ok41
