import OctSoloVerify

/-! Exact one-block certificate, relative orientation 4, site 0. -/
set_option autoImplicit false
set_option maxHeartbeats 180000000
set_option maxRecDepth 40000
namespace Oct.One

def case40 : Plan :=
  .fork (.far 3) [
    ([0],.leaf [(5,-3),(6,0),(-1,4),(10,-6),(4,6)] [.arm false 4 4 4,.arm false 4 6 4,.arm true 0 0 1,.arm true 0 9 5,.tip 3 0]),
    ([1],.fork (.far 5) [
      ([0],.leaf [(2,0),(1,0),(2,-1),(3,-1),(2,0)] [.arm false 4 6 4,.arm false 0 7 5,.arm true 0 1 5,.tip 3 1,.tip 5 0]),
      ([1],.leaf [(1,2),(1,2)] [.arm false 0 7 5,.tip 5 1]),
      ([2],.leaf [(-32,64),(4,3),(4,2),(5,4),(5,4)] [.rad true,.arm false 4 6 4,.arm true 0 0 1,.tip 3 1,.tip 5 2]),
      ([3],.leaf [(-3,3),(3,0),(-5,4),(0,4),(2,2)] [.arm false 5 11 0,.arm true 0 0 1,.arm true 0 9 5,.tip 3 1,.tip 5 3]),
      ([4],.fork (.hit true 0) [
        ([0,1,2,3,4,5,6,7],.fork (.hit false 5) [
          ([0,1,2,3,4,5,6,8],.fork (.hit false 0) [
            ([0,1,2,3,4,5,6,7],.leaf [(4,5),(6,2),(-2,3),(-3,3),(1,9)] [.tip 3 1,.tip 5 4,.arm true 0 1 9,.arm false 5 5 6,.arm false 0 3 9]),
            ([8],.leaf [(1,0),(1,0)] [.tip 5 4,.arm false 0 2 5])]),
          ([7],.fork (.hit false 0) [
            ([0,1,2,3,4,5,6,7],.leaf [(11,7),(9,4),(2,0),(12,-6),(8,12)] [.tip 3 1,.tip 5 4,.arm true 0 1 9,.arm false 5 12 0,.arm false 0 3 9]),
            ([8],.leaf [(1,0),(1,0)] [.tip 5 4,.arm false 0 2 5])])]),
        ([8],.fork (.hit false 0) [
          ([0,1,2,3,4,5,6,7],.leaf [(6,4),(5,2),(1,1),(6,-4),(4,7)] [.tip 3 1,.tip 5 4,.arm true 0 0 5,.arm true 0 8 5,.arm false 0 3 9]),
          ([8],.leaf [(1,0),(1,0)] [.tip 5 4,.arm false 0 2 5])])]),
      ([5],.leaf [(1,0),(1,0)] [.arm false 0 3 5,.tip 5 5]),
      ([6],.fork (.hit true 0) [
        ([0,1,2,3,4,5,6,7],.leaf [(0,6),(22,-2),(13,9),(3,7),(10,2)] [.arm false 5 11 0,.arm false 0 15 5,.tip 3 1,.tip 5 6,.arm true 0 1 9]),
        ([8],.leaf [(-6,14),(9,5),(7,0),(4,3),(4,-2)] [.arm false 0 15 5,.tip 3 1,.tip 5 6,.arm true 0 0 5,.arm true 0 8 5])]),
      ([7],.leaf [(6,-3),(8,-3),(8,0),(1,4),(1,7)] [.arm false 5 11 0,.arm true 0 9 5,.arm true 5 13 0,.tip 3 1,.tip 5 7])]),
    ([2],.leaf [(0,16),(1,1),(1,1)] [.rad true,.arm true 1 2 0,.tip 3 2]),
    ([3],.leaf [(16,0),(1,0),(1,0)] [.rad true,.arm true 5 3 0,.tip 3 3]),
    ([4],.fork (.hit false 0) [
      ([0,1,2,4,5,6,7,8],.leaf [(1,0),(1,0)] [.tip 3 4,.arm false 0 2 3]),
      ([3],.fork (.far 1) [
        ([0],.leaf [(6,-4),(-2,3),(1,1),(3,0)] [.arm true 5 13 0,.tip 3 4,.arm false 0 7 1,.tip 1 0]),
        ([1],.leaf [(-2,2),(4,1),(3,3),(3,1)] [.arm true 5 13 0,.tip 3 4,.arm false 0 3 1,.tip 1 1]),
        ([2],.leaf [(4,-2),(2,4),(1,0),(3,3)] [.arm true 5 13 0,.tip 3 4,.arm false 0 7 1,.tip 1 2]),
        ([3],.leaf [(32,64),(1,0),(2,1),(3,2),(2,2)] [.rad true,.arm false 5 1 0,.arm true 4 6 4,.tip 3 4,.tip 1 3]),
        ([4],.leaf [(0,1),(0,1)] [.arm false 0 2 1,.tip 1 4]),
        ([5],.leaf [(1,0),(1,0)] [.arm false 0 3 1,.tip 1 5]),
        ([6],.leaf [(0,64),(2,1),(2,0),(1,0),(3,1)] [.rad true,.arm false 1 0 0,.arm true 4 12 4,.tip 3 4,.tip 1 6]),
        ([7],.leaf [(0,112),(0,2),(2,1),(3,1),(3,1)] [.rad true,.arm false 1 0 0,.arm true 4 6 4,.tip 3 4,.tip 1 7])])]),
    ([5],.fork (.far 5) [
      ([0],.leaf [(3,3),(18,4),(4,0),(4,10),(9,13)] [.arm false 4 6 4,.arm false 0 7 5,.arm true 0 9 5,.tip 3 5,.tip 5 0]),
      ([1],.leaf [(1,2),(1,2)] [.arm false 0 7 5,.tip 5 1]),
      ([2],.leaf [(112,0),(3,2),(2,2),(5,4),(8,5)] [.rad true,.arm false 4 6 4,.arm true 0 0 1,.tip 3 5,.tip 5 2]),
      ([3],.leaf [(-3,3),(-3,4),(6,-2),(8,1),(5,4)] [.arm false 5 11 0,.arm true 0 9 5,.arm true 5 13 0,.tip 3 5,.tip 5 3]),
      ([4],.fork (.hit false 5) [
        ([0,1,2,3,4,5,6,8],.fork (.hit false 0) [
          ([0,1,2,3,4,5,6,7],.leaf [(1,0),(1,0)] [.tip 3 5,.arm false 0 3 9]),
          ([8],.leaf [(1,0),(1,0)] [.tip 5 4,.arm false 0 2 5])]),
        ([7],.fork (.hit false 0) [
          ([0,1,2,3,4,5,6,7],.leaf [(1,0),(1,0)] [.tip 3 5,.arm false 0 3 9]),
          ([8],.leaf [(1,0),(1,0)] [.tip 5 4,.arm false 0 2 5])])]),
      ([5],.leaf [(1,0),(1,0)] [.arm false 0 3 5,.tip 5 5]),
      ([6],.fork (.hit false 5) [
        ([0,1,2,3,4,5,6,8],.fork (.hit false 0) [
          ([0,1,2,3,4,5,6,7],.leaf [(1,0),(1,0)] [.tip 3 5,.arm false 0 3 9]),
          ([8],.leaf [(6,-2),(5,4),(12,8),(-3,3),(22,6)] [.arm true 0 9 5,.tip 3 5,.tip 5 6,.arm false 5 5 6,.arm false 0 8 5])]),
        ([7],.fork (.hit false 0) [
          ([0,1,2,3,4,5,6,7],.leaf [(1,0),(1,0)] [.tip 3 5,.arm false 0 3 9]),
          ([8],.leaf [(0,1),(8,1),(9,8),(6,-3),(10,12)] [.arm true 0 9 5,.tip 3 5,.tip 5 6,.arm false 5 12 0,.arm false 0 8 5])])]),
      ([7],.leaf [(-3,3),(-3,4),(16,6),(8,1),(13,9)] [.arm false 5 11 0,.arm true 0 9 5,.arm true 5 13 0,.tip 3 5,.tip 5 7])]),
    ([6],.leaf [(64,-16),(5,4),(5,4),(10,8)] [.rad false,.arm false 1 0 0,.arm true 4 6 4,.tip 3 6]),
    ([7],.leaf [(32,0),(1,0),(1,0)] [.rad true,.arm true 5 7 0,.tip 3 7])]

theorem ok40 : verify 4 0 6 init case40 = true := by decide +kernel

end Oct.One
#print axioms Oct.One.ok40
