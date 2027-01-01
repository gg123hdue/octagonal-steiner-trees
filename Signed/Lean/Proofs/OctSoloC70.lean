import OctSoloVerify

/-! Exact one-block certificate, relative orientation 7, site 0. -/
set_option autoImplicit false
set_option maxHeartbeats 180000000
set_option maxRecDepth 40000
namespace Oct.One

def case70 : Plan :=
  .fork (.far 2) [
    ([0],.leaf [(32,0),(1,1),(2,0),(3,1)] [.rad true,.arm false 4 6 0,.arm true 5 0 1,.tip 2 0]),
    ([1],.fork (.far 0) [
      ([0],.leaf [(-64,96),(1,0),(-2,2),(-1,2)] [.rad true,.arm false 4 6 0,.arm true 5 0 1,.tip 0 0]),
      ([1],.leaf [(1,0),(1,0)] [.arm false 0 7 0,.tip 0 1]),
      ([2],.leaf [(16,112),(2,1),(0,2),(3,1),(3,1)] [.rad true,.arm false 4 6 0,.arm true 5 0 1,.tip 2 1,.tip 0 2]),
      ([3],.leaf [(112,176),(1,1),(2,3),(7,3),(4,4)] [.rad true,.arm false 4 4 0,.arm true 5 0 1,.tip 2 1,.tip 0 3]),
      ([4],.leaf [(1,0),(-8,20),(1,2),(8,8),(8,-3)] [.arm false 5 5 1,.arm false 0 14 0,.arm true 5 0 1,.tip 2 1,.tip 0 4]),
      ([5],.fork (.hit false 0) [
        ([0,1,2,3,4,5,6,8],.leaf [(1,0),(1,0)] [.tip 2 1,.arm false 0 7 6]),
        ([7],.leaf [(1,0),(1,0)] [.tip 0 5,.arm false 0 3 0])]),
      ([6],.leaf [(1,0),(20,-2),(1,2),(8,8),(8,-3)] [.arm false 5 5 1,.arm false 0 14 0,.arm true 5 0 1,.tip 2 1,.tip 0 6]),
      ([7],.leaf [(-1,1),(3,-1),(4,0),(8,0),(12,-1)] [.arm false 5 5 1,.arm true 5 0 1,.arm true 0 13 0,.tip 2 1,.tip 0 7])]),
    ([2],.leaf [(-16,32),(1,0),(1,0)] [.rad true,.arm true 5 2 0,.tip 2 2]),
    ([3],.leaf [(-32,48),(-1,1),(0,1),(-1,2)] [.rad false,.arm false 5 5 1,.arm true 4 3 0,.tip 2 3]),
    ([4],.fork (.far 4) [
      ([0],.leaf [(1,2),(-1,2),(7,0),(0,2),(9,0)] [.arm false 0 3 4,.arm false 5 5 1,.arm true 5 0 1,.tip 2 4,.tip 4 0]),
      ([1],.fork (.hit true 0) [
        ([0,1,2,3,4,5,7,8],.fork (.hit false 5) [
          ([0,1,2,4,5,6,7,8],.fork (.hit false 0) [
            ([0,1,2,3,4,5,7,8],.leaf [(4,6),(0,5),(1,2),(-1,1),(10,3)] [.tip 2 4,.tip 4 1,.arm true 0 6 2,.arm false 5 5 3,.arm false 0 3 2]),
            ([6],.leaf [(1,0),(1,0)] [.tip 4 1,.arm false 0 7 4])]),
          ([3],.fork (.hit false 0) [
            ([0,1,2,3,4,5,7,8],.leaf [(4,4),(1,3),(0,2),(-1,1),(8,2)] [.tip 2 4,.tip 4 1,.arm true 0 6 2,.arm false 5 1 1,.arm false 0 3 2]),
            ([6],.leaf [(1,0),(1,0)] [.tip 4 1,.arm false 0 7 4])])]),
        ([6],.fork (.hit false 0) [
          ([0,1,2,3,4,5,7,8],.leaf [(-1,1),(6,-1),(4,-1),(4,-2),(-3,6)] [.arm true 0 6 4,.tip 2 4,.tip 4 1,.arm true 0 13 4,.arm false 0 3 2]),
          ([6],.leaf [(1,0),(1,0)] [.tip 4 1,.arm false 0 7 4])])]),
      ([2],.leaf [(3,1),(7,7),(16,-4),(4,14),(14,15)] [.arm false 5 5 1,.arm true 5 0 1,.arm true 0 13 0,.tip 2 4,.tip 4 2]),
      ([3],.leaf [(-32,48),(3,-1),(8,0),(2,7),(7,3)] [.rad false,.arm false 1 0 5,.arm true 0 13 0,.tip 2 4,.tip 4 3]),
      ([4],.leaf [(-1,2),(-1,2)] [.arm false 0 2 5,.tip 4 4]),
      ([5],.leaf [(0,1),(0,1)] [.arm false 0 3 4,.tip 4 5]),
      ([6],.leaf [(-2,4),(4,2),(3,1),(4,2),(1,5)] [.arm false 1 0 5,.arm false 0 2 5,.arm true 0 6 4,.tip 2 4,.tip 4 6]),
      ([7],.leaf [(48,-16),(0,2),(2,1),(3,1),(3,1)] [.rad true,.arm false 1 0 5,.arm true 0 6 4,.tip 2 4,.tip 4 7])]),
    ([5],.fork (.hit true 5) [
      ([0,1,2,4,5,6,7,8],.fork (.far 4) [
        ([0],.leaf [(-6,5),(0,6),(9,-2),(7,0),(10,0)] [.arm false 5 5 1,.arm false 0 14 0,.tip 2 5,.arm true 5 0 3,.tip 4 0]),
        ([1],.fork (.hit false 0) [
          ([0,1,2,3,4,5,7,8],.leaf [(0,1),(0,1)] [.tip 2 5,.arm false 0 3 2]),
          ([6],.leaf [(1,0),(1,0)] [.tip 4 1,.arm false 0 7 4])]),
        ([2],.leaf [(3,-1),(7,0),(7,0),(3,6)] [.arm false 4 4 0,.tip 2 5,.arm true 5 0 3,.tip 4 2]),
        ([3],.leaf [(2,-1),(-4,6),(7,16),(1,2),(12,14)] [.arm false 5 5 1,.arm true 0 13 0,.tip 2 5,.arm true 5 0 3,.tip 4 3]),
        ([4],.leaf [(-1,2),(-1,2)] [.arm false 0 2 5,.tip 4 4]),
        ([5],.leaf [(0,1),(0,1)] [.arm false 0 3 4,.tip 4 5]),
        ([6],.leaf [(3,-2),(5,0),(2,-1),(2,1),(0,3)] [.arm false 5 1 5,.arm false 0 2 5,.arm true 0 6 4,.tip 2 5,.tip 4 6]),
        ([7],.leaf [(12,-2),(5,-3),(6,-2),(4,8),(5,8)] [.arm false 1 8 5,.arm true 0 4 4,.arm true 0 6 4,.tip 2 5,.tip 4 7])]),
      ([3],.fork (.far 4) [
        ([0],.leaf [(4,-1),(-2,6),(-2,7),(7,0),(3,3)] [.arm false 5 5 1,.arm false 0 14 0,.tip 2 5,.arm true 5 1 1,.tip 4 0]),
        ([1],.fork (.hit false 0) [
          ([0,1,2,3,4,5,7,8],.leaf [(0,1),(0,1)] [.tip 2 5,.arm false 0 3 2]),
          ([6],.leaf [(1,0),(1,0)] [.tip 4 1,.arm false 0 7 4])]),
        ([2],.leaf [(2,-1),(5,-3),(3,1),(-2,4),(4,2)] [.arm false 4 4 0,.arm false 5 5 1,.arm true 5 0 1,.tip 2 5,.tip 4 2]),
        ([3],.leaf [(1,0),(1,2),(-4,6),(8,14),(12,13)] [.arm false 5 5 1,.arm true 5 0 1,.arm true 0 13 0,.tip 2 5,.tip 4 3]),
        ([4],.leaf [(-1,2),(-1,2)] [.arm false 0 2 5,.tip 4 4]),
        ([5],.leaf [(0,1),(0,1)] [.arm false 0 3 4,.tip 4 5]),
        ([6],.leaf [(3,-2),(5,0),(2,-1),(2,1),(0,3)] [.arm false 5 1 5,.arm false 0 2 5,.arm true 0 6 4,.tip 2 5,.tip 4 6]),
        ([7],.leaf [(6,-1),(-3,3),(-4,4),(8,0),(3,5)] [.arm false 1 0 5,.arm true 0 4 4,.arm true 0 6 4,.tip 2 5,.tip 4 7])])]),
    ([6],.leaf [(-2,2),(-1,1),(-1,1),(1,1),(1,2)] [.arm false 1 0 5,.arm false 5 1 5,.arm false 0 2 5,.arm true 0 6 4,.tip 2 6]),
    ([7],.leaf [(64,0),(1,0),(3,0),(4,0)] [.rad false,.arm false 5 1 5,.arm true 0 7 0,.tip 2 7])]

theorem ok70 : verify 7 0 6 init case70 = true := by decide +kernel

end Oct.One
#print axioms Oct.One.ok70
