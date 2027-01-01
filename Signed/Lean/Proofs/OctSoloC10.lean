import OctSoloVerify

/-! Exact one-block certificate, relative orientation 1, site 0. -/
set_option autoImplicit false
set_option maxHeartbeats 180000000
set_option maxRecDepth 40000
namespace Oct.One

def case10 : Plan :=
  .fork (.far 2) [
    ([0],.leaf [(4,3),(-1,2),(5,0),(-2,4),(12,4)] [.arm false 4 6 4,.arm false 0 7 4,.arm true 1 0 1,.arm true 0 8 1,.tip 2 0]),
    ([1],.fork (.hit false 0) [
      ([0,1,2,3,4,5,7,8],.leaf [(0,1),(0,1)] [.tip 2 1,.arm false 0 7 2]),
      ([6],.fork (.far 4) [
        ([0],.leaf [(1,0),(8,-2),(-2,2),(8,-2),(-1,2)] [.arm false 4 6 4,.arm false 0 7 4,.arm true 1 0 1,.tip 2 1,.tip 4 0]),
        ([1],.leaf [(0,1),(0,1)] [.arm false 0 7 4,.tip 4 1]),
        ([2],.leaf [(192,-48),(5,2),(1,0),(2,3),(2,3)] [.rad false,.arm false 4 6 4,.arm true 1 0 1,.tip 2 1,.tip 4 2]),
        ([3],.leaf [(160,32),(1,1),(2,3),(7,3),(4,4)] [.rad true,.arm false 4 4 5,.arm true 1 0 1,.tip 2 1,.tip 4 3]),
        ([4],.leaf [(-1,1),(0,2),(4,0),(1,1)] [.arm true 0 2 0,.tip 2 1,.arm false 0 3 4,.tip 4 4]),
        ([5],.leaf [(1,0),(1,0)] [.arm false 0 3 4,.tip 4 5]),
        ([6],.leaf [(-1,1),(0,2),(-1,3),(4,0)] [.arm true 0 2 0,.tip 2 1,.arm false 0 2 4,.tip 4 6]),
        ([7],.leaf [(-1,1),(0,2),(-1,1),(0,2)] [.arm true 0 2 0,.tip 2 1,.arm false 0 2 4,.tip 4 7])])]),
    ([2],.leaf [(128,-32),(0,1),(1,1),(1,2)] [.rad false,.arm false 4 4 5,.arm true 0 2 0,.tip 2 2]),
    ([3],.leaf [(64,16),(1,0),(3,0),(4,0)] [.rad false,.arm false 5 5 5,.arm true 0 3 0,.tip 2 3]),
    ([4],.fork (.far 0) [
      ([0],.fork (.hit false 0) [
        ([0,1,2,3,4,5,6,8],.leaf [(-16,18),(15,-2),(11,17),(10,2),(20,3)] [.arm false 5 10 5,.arm true 5 4 4,.tip 2 4,.tip 0 0,.arm false 0 3 6]),
        ([7],.leaf [(-4,8),(8,1),(5,9),(17,11),(6,20)] [.arm false 5 10 5,.arm true 5 4 4,.tip 2 4,.tip 0 0,.arm false 0 13 0])]),
      ([1],.fork (.hit false 0) [
        ([0,1,2,3,4,5,6,8],.leaf [(-12,10),(7,-3),(3,7),(2,5),(14,1)] [.arm false 5 10 5,.arm true 5 4 4,.tip 2 4,.tip 0 1,.arm false 0 3 6]),
        ([7],.leaf [(1,0),(1,0)] [.tip 0 1,.arm false 0 7 0])]),
      ([2],.leaf [(-4,8),(-4,8),(8,1),(5,9),(-3,8)] [.arm false 5 10 5,.arm false 0 14 0,.arm true 5 4 4,.tip 2 4,.tip 0 2]),
      ([3],.leaf [(-2,2),(1,0),(1,0)] [.arm true 4 13 0,.tip 2 4,.tip 0 3]),
      ([4],.leaf [(1,0),(1,0)] [.arm false 0 2 0,.tip 0 4]),
      ([5],.leaf [(1,0),(1,0)] [.arm false 0 3 0,.tip 0 5]),
      ([6],.leaf [(-2,4),(1,1),(0,1),(1,2),(-2,4)] [.arm false 1 0 1,.arm false 0 2 0,.arm true 5 4 4,.tip 2 4,.tip 0 6]),
      ([7],.leaf [(-32,64),(0,2),(2,1),(3,1),(3,1)] [.rad true,.arm false 1 0 1,.arm true 4 6 4,.tip 2 4,.tip 0 7])]),
    ([5],.fork (.far 0) [
      ([0],.fork (.hit false 0) [
        ([0,1,2,3,4,5,6,8],.leaf [(1,0),(1,0)] [.tip 2 5,.arm false 0 3 6]),
        ([7],.leaf [(-12,10),(7,-3),(-8,13),(15,5),(46,-12)] [.arm false 5 10 5,.arm true 5 4 4,.tip 2 5,.tip 0 0,.arm false 0 13 0])]),
      ([1],.fork (.hit false 0) [
        ([0,1,2,3,4,5,6,8],.leaf [(1,0),(1,0)] [.tip 2 5,.arm false 0 3 6]),
        ([7],.leaf [(1,0),(1,0)] [.tip 0 1,.arm false 0 7 0])]),
      ([2],.leaf [(1,0),(1,0)] [.arm true 0 2 0,.tip 0 2]),
      ([3],.leaf [(1,0),(-2,2),(2,0),(3,0)] [.arm true 0 2 0,.arm true 4 13 0,.tip 2 5,.tip 0 3]),
      ([4],.leaf [(1,0),(1,0)] [.arm false 0 2 0,.tip 0 4]),
      ([5],.leaf [(1,0),(1,0)] [.arm false 0 3 0,.tip 0 5]),
      ([6],.leaf [(4,-1),(1,4),(1,0),(4,1),(8,0)] [.arm false 1 0 1,.arm false 0 2 0,.arm true 5 4 4,.tip 2 5,.tip 0 6]),
      ([7],.leaf [(0,16),(4,-1),(1,0),(4,0),(-1,4)] [.rad true,.arm false 1 0 1,.arm true 5 4 4,.tip 2 5,.tip 0 7])]),
    ([6],.leaf [(64,-16),(5,4),(5,4),(10,8)] [.rad false,.arm false 1 0 1,.arm true 4 6 4,.tip 2 6]),
    ([7],.leaf [(64,0),(1,0),(2,1),(3,1)] [.rad false,.arm false 5 1 1,.arm true 4 7 0,.tip 2 7])]

theorem ok10 : verify 1 0 6 init case10 = true := by decide +kernel

end Oct.One
#print axioms Oct.One.ok10
