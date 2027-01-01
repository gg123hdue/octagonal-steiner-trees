import OctSoloVerify

/-! Exact one-block certificate, relative orientation 4, site 2. -/
set_option autoImplicit false
set_option maxHeartbeats 180000000
set_option maxRecDepth 40000
namespace Oct.One

def case42 : Plan :=
  .fork (.far 4) [
    ([0],.leaf [(64,-16),(3,1),(3,1)] [.rad false,.arm false 4 6 4,.tip 4 0]),
    ([1],.leaf [(3,-2),(4,2),(5,-2),(6,-4),(8,1)] [.arm false 0 3 5,.arm false 0 7 5,.arm true 0 1 5,.arm true 0 9 5,.tip 4 1]),
    ([2],.leaf [(160,16),(3,1),(3,1),(6,2)] [.rad true,.arm false 5 4 4,.arm true 1 2 0,.tip 4 2]),
    ([3],.leaf [(32,0),(0,1),(1,1),(1,2)] [.rad true,.arm false 5 5 0,.arm true 5 3 0,.tip 4 3]),
    ([4],.fork (.far 3) [
      ([0],.leaf [(-2,3),(16,-7),(12,-2),(5,3),(13,0)] [.arm false 5 11 0,.arm false 0 15 5,.arm true 0 9 5,.tip 4 4,.tip 3 0]),
      ([1],.leaf [(3,-1),(-2,2),(3,-1),(-1,2),(3,0)] [.arm false 0 3 5,.arm false 0 15 5,.arm true 0 1 5,.tip 4 4,.tip 3 1]),
      ([2],.leaf [(6,0),(2,4),(8,-2),(5,3),(11,3)] [.arm false 5 11 0,.arm true 0 9 5,.arm true 5 13 0,.tip 4 4,.tip 3 2]),
      ([3],.leaf [(8,-4),(6,-3),(12,1),(3,7),(11,3)] [.arm false 5 11 0,.arm true 0 9 5,.arm true 5 13 0,.tip 4 4,.tip 3 3]),
      ([4],.leaf [(2,3),(2,3),(3,1),(1,5)] [.arm false 0 2 1,.arm true 4 4 5,.tip 4 4,.tip 3 4]),
      ([5],.leaf [(2,3),(1,5),(1,5),(2,3),(2,10)] [.arm false 0 2 1,.arm false 0 3 5,.arm true 0 5 5,.tip 4 4,.tip 3 5]),
      ([6],.leaf [(-16,32),(-8,6),(3,-1),(-4,3),(-1,2)] [.rad true,.arm false 1 8 1,.arm true 4 6 4,.tip 4 4,.tip 3 6]),
      ([7],.leaf [(3,0),(7,1),(8,-2),(0,7),(4,6)] [.arm false 1 0 0,.arm true 4 6 4,.arm true 5 13 0,.tip 4 4,.tip 3 7])]),
    ([5],.fork (.far 5) [
      ([0],.leaf [(4,1),(3,-1),(6,-4),(-2,5),(1,3)] [.arm false 0 7 5,.arm true 0 1 5,.arm true 0 9 5,.tip 4 5,.tip 5 0]),
      ([1],.leaf [(32,0),(-3,3),(-2,2),(-3,3),(-2,2)] [.rad true,.arm false 0 3 5,.arm true 0 1 5,.tip 4 5,.tip 5 1]),
      ([2],.leaf [(-1,2),(-2,2),(2,0),(-1,3),(4,1)] [.arm false 5 4 4,.arm false 4 6 4,.arm true 0 9 5,.tip 4 5,.tip 5 2]),
      ([3],.leaf [(3,0),(0,2),(3,-1),(5,1),(2,1)] [.arm false 0 15 5,.arm true 0 9 5,.arm true 5 13 0,.tip 4 5,.tip 5 3]),
      ([4],.leaf [(2,1),(-1,2),(4,1),(-1,2),(6,2)] [.arm false 0 2 1,.arm false 0 3 5,.arm true 4 4 5,.tip 4 5,.tip 5 4]),
      ([5],.leaf [(1,1),(0,1),(0,2),(1,0)] [.arm false 0 3 5,.arm true 0 5 5,.tip 4 5,.tip 5 5]),
      ([6],.leaf [(8,2),(0,2),(5,-1),(12,2),(-1,2)] [.arm false 0 15 5,.arm true 0 1 5,.arm true 0 5 5,.tip 4 5,.tip 5 6]),
      ([7],.leaf [(1,1),(0,1),(-1,2),(1,2),(2,0)] [.arm false 0 15 5,.arm true 0 1 5,.arm true 5 13 0,.tip 4 5,.tip 5 7])]),
    ([6],.fork (.far 3) [
      ([0],.leaf [(7,0),(-12,10),(-1,9),(5,3),(4,12)] [.arm false 5 11 0,.arm false 0 15 5,.arm true 0 9 5,.tip 4 6,.tip 3 0]),
      ([1],.leaf [(20,-6),(-1,5),(2,0),(3,7),(4,12)] [.arm false 0 15 5,.arm true 0 1 5,.arm true 0 9 5,.tip 4 6,.tip 3 1]),
      ([2],.leaf [(-1,2),(3,-1),(0,6),(5,3),(0,4)] [.arm false 5 11 0,.arm true 0 9 5,.arm true 5 13 0,.tip 4 6,.tip 3 2]),
      ([3],.leaf [(1,0),(0,2),(0,2),(3,1),(4,0)] [.arm false 5 5 0,.arm true 5 7 0,.arm true 5 13 0,.tip 4 6,.tip 3 3]),
      ([4],.leaf [(2,0),(2,-1),(3,1),(3,1),(4,-1)] [.arm false 0 2 1,.arm true 4 4 5,.arm true 4 6 4,.tip 4 6,.tip 3 4]),
      ([5],.leaf [(-8,10),(0,4),(-1,1),(9,-2),(4,4)] [.arm false 0 15 5,.arm true 4 4 5,.arm true 0 5 5,.tip 4 6,.tip 3 5]),
      ([6],.leaf [(-1,2),(2,3),(3,1),(-2,4)] [.arm false 1 0 0,.arm true 4 6 4,.tip 4 6,.tip 3 6]),
      ([7],.leaf [(-2,2),(-1,2),(0,1),(-1,2),(-2,3)] [.arm false 5 1 0,.arm true 4 6 4,.arm true 5 7 0,.tip 4 6,.tip 3 7])]),
    ([7],.leaf [(-16,16),(1,1),(4,2),(5,3)] [.rad false,.arm false 5 1 0,.arm true 5 7 0,.tip 4 7])]

theorem ok42 : verify 4 2 6 init case42 = true := by decide +kernel

end Oct.One
#print axioms Oct.One.ok42
