import OctSoloVerify

/-! Exact one-block certificate, relative orientation 5, site 1. -/
set_option autoImplicit false
set_option maxHeartbeats 180000000
set_option maxRecDepth 40000
namespace Oct.One

def case51 : Plan :=
  .fork (.far 3) [
    ([0],.leaf [(0,16),(1,1),(1,1)] [.rad true,.arm true 1 0 1,.tip 3 0]),
    ([1],.leaf [(-1,2),(-1,2),(-2,4)] [.arm false 0 7 4,.arm true 1 1 5,.tip 3 1]),
    ([2],.leaf [(16,0),(1,0),(1,0)] [.rad true,.arm true 5 2 0,.tip 3 2]),
    ([3],.leaf [(-32,48),(1,0),(0,2),(1,2)] [.rad true,.arm false 5 5 0,.arm true 5 3 0,.tip 3 3]),
    ([4],.fork (.far 5) [
      ([0],.leaf [(64,0),(1,1),(1,1),(2,2),(4,2)] [.rad true,.arm false 0 7 4,.arm true 1 1 5,.tip 3 4,.tip 5 0]),
      ([1],.leaf [(64,16),(1,4),(1,0),(4,1),(4,1)] [.rad false,.arm false 0 3 5,.arm true 0 5 5,.tip 3 4,.tip 5 1]),
      ([2],.leaf [(0,3),(2,2),(8,-1),(-4,8),(-1,8)] [.arm false 4 12 0,.arm true 1 9 5,.arm true 4 13 0,.tip 3 4,.tip 5 2]),
      ([3],.fork (.hit false 1) [
        ([0,1,2,3,4,5,6,7],.leaf [(1,0),(1,0)] [.tip 3 4,.arm false 1 2 9]),
        ([8],.leaf [(-1,1),(2,0),(2,2),(-1,4),(12,-4)] [.arm false 0 7 4,.arm true 1 9 5,.tip 3 4,.tip 5 3,.arm false 1 9 5])]),
      ([4],.leaf [(1,0),(1,0)] [.arm false 0 2 5,.tip 5 4]),
      ([5],.leaf [(64,16),(0,2),(1,0),(1,2)] [.rad true,.arm false 0 3 5,.arm true 0 5 5,.tip 5 5]),
      ([6],.fork (.hit false 1) [
        ([0,1,2,3,4,5,6,7],.leaf [(1,0),(1,0)] [.tip 3 4,.arm false 1 2 9]),
        ([8],.leaf [(1,0),(1,0)] [.tip 5 6,.arm false 1 0 5])]),
      ([7],.fork (.hit true 1) [
        ([0,1,2,3,4,5,6,7],.fork (.hit false 1) [
          ([0,1,2,3,4,5,6,7],.leaf [(1,0),(1,0)] [.tip 3 4,.arm false 1 2 9]),
          ([8],.leaf [(1,0),(-4,8),(9,4),(2,0),(32,-8)] [.arm false 0 7 4,.tip 3 4,.tip 5 7,.arm true 1 1 3,.arm false 1 9 5])]),
        ([8],.fork (.hit false 1) [
          ([0,1,2,3,4,5,6,7],.leaf [(1,0),(1,0)] [.tip 3 4,.arm false 1 2 9]),
          ([8],.leaf [(1,0),(8,1),(11,9),(2,1),(6,18)] [.arm true 0 5 5,.tip 3 4,.tip 5 7,.arm true 1 0 5,.arm false 1 9 5])])])]),
    ([5],.fork (.far 5) [
      ([0],.leaf [(32,0),(1,1),(1,1),(2,1),(2,1)] [.rad true,.arm false 0 7 4,.arm true 1 1 5,.tip 3 5,.tip 5 0]),
      ([1],.leaf [(-32,64),(1,0),(1,0),(2,0)] [.rad true,.arm false 0 7 4,.arm true 1 1 5,.tip 5 1]),
      ([2],.leaf [(4,-1),(6,2),(4,-1),(6,2),(5,4)] [.arm false 4 12 0,.arm true 1 9 5,.arm true 4 13 0,.tip 3 5,.tip 5 2]),
      ([3],.fork (.hit false 1) [
        ([0,1,2,3,4,5,6,7],.fork (.hit true 1) [
          ([0,1,2,3,4,5,6,7],.leaf [(4,0),(23,3),(9,-1),(6,8),(4,6)] [.arm false 4 12 0,.tip 3 5,.tip 5 3,.arm false 1 2 9,.arm true 1 1 3]),
          ([8],.leaf [(2,-1),(7,-2),(3,-1),(0,2),(2,0)] [.arm true 0 5 5,.tip 3 5,.tip 5 3,.arm false 1 2 9,.arm true 1 0 5])]),
        ([8],.leaf [(-2,2),(2,3),(1,4),(3,3),(0,5)] [.arm false 4 12 0,.arm true 1 9 5,.tip 3 5,.tip 5 3,.arm false 1 9 5])]),
      ([4],.leaf [(1,0),(1,0)] [.arm false 0 2 5,.tip 5 4]),
      ([5],.leaf [(4,0),(0,1),(1,2),(3,-1)] [.arm false 0 3 5,.arm true 0 5 5,.tip 3 5,.tip 5 5]),
      ([6],.fork (.hit false 1) [
        ([0,1,2,3,4,5,6,7],.leaf [(12,-8),(8,-2),(15,0),(7,1),(2,12)] [.arm false 4 12 0,.arm true 1 9 5,.tip 3 5,.tip 5 6,.arm false 1 2 9]),
        ([8],.leaf [(1,0),(1,0)] [.tip 5 6,.arm false 1 0 5])]),
      ([7],.fork (.hit true 1) [
        ([0,1,2,3,4,5,6,7],.fork (.hit false 1) [
          ([0,1,2,3,4,5,6,7],.leaf [(-1,2),(16,-4),(-1,2),(-2,4),(-4,8)] [.arm false 0 7 4,.tip 3 5,.tip 5 7,.arm true 1 1 3,.arm false 1 2 9]),
          ([8],.leaf [(1,0),(-2,4),(3,2),(2,0),(-4,8)] [.arm false 0 7 4,.tip 3 5,.tip 5 7,.arm true 1 1 3,.arm false 1 9 5])]),
        ([8],.fork (.hit false 1) [
          ([0,1,2,3,4,5,6,7],.leaf [(-1,2),(3,9),(4,1),(2,3),(10,3)] [.arm true 0 5 5,.tip 3 5,.tip 5 7,.arm true 1 0 5,.arm false 1 2 9]),
          ([8],.leaf [(2,-1),(7,-3),(3,3),(2,0),(14,-4)] [.arm true 0 5 5,.tip 3 5,.tip 5 7,.arm true 1 0 5,.arm false 1 9 5])])])]),
    ([6],.fork (.hit false 4) [
      ([0,1,2,3,4,5,6,8],.fork (.hit true 4) [
        ([0,1,2,3,4,5,6,8],.fork (.hit false 1) [
          ([0,1,2,4,5,6,7,8],.leaf [(1,0),(1,0)] [.tip 3 6,.arm false 1 0 3]),
          ([3],.fork (.far 1) [
            ([0],.leaf [(3,19),(0,1),(8,-2),(-1,4),(6,15)] [.tip 3 6,.arm false 4 4 6,.arm true 4 7 6,.arm false 1 3 1,.tip 1 0]),
            ([1],.leaf [(3,19),(0,1),(8,-2),(5,19),(30,6)] [.tip 3 6,.arm false 4 4 6,.arm true 4 7 6,.arm false 1 3 1,.tip 1 1]),
            ([2],.leaf [(0,48),(1,1),(3,1),(-2,2),(2,1)] [.rad false,.arm false 5 1 1,.tip 3 6,.arm true 4 14 6,.tip 1 2]),
            ([3],.leaf [(-1,1),(8,-2),(-1,5),(-2,2),(8,-2)] [.arm false 5 1 1,.tip 3 6,.arm false 4 1 1,.arm true 4 7 6,.tip 1 3]),
            ([4],.leaf [(1,0),(1,0)] [.arm false 1 2 1,.tip 1 4]),
            ([5],.leaf [(-1,1),(8,-2),(-2,2),(-1,5),(2,1)] [.arm false 5 1 1,.tip 3 6,.arm true 4 7 6,.arm false 1 2 1,.tip 1 5]),
            ([6],.leaf [(0,1),(0,1)] [.arm false 1 0 1,.tip 1 6]),
            ([7],.leaf [(96,-32),(4,6),(1,0),(2,3),(3,3)] [.rad false,.arm false 5 9 1,.arm true 4 7 0,.tip 3 6,.tip 1 7])])]),
        ([7],.fork (.far 1) [
          ([0],.leaf [(1,9),(0,1),(-2,3),(0,2),(3,5)] [.tip 3 6,.arm false 4 4 6,.arm true 4 6 0,.arm true 4 12 0,.tip 1 0]),
          ([1],.leaf [(5,15),(4,0),(14,-3),(-2,12),(9,3)] [.tip 3 6,.arm false 4 4 6,.arm true 4 4 6,.arm true 4 12 0,.tip 1 1]),
          ([2],.leaf [(4,-1),(2,9),(5,1),(2,0),(9,2)] [.arm true 4 7 0,.tip 3 6,.arm false 4 1 1,.arm false 4 5 6,.tip 1 2]),
          ([3],.leaf [(-1,1),(-1,1),(4,-1),(0,2),(4,-1)] [.arm false 5 1 1,.arm true 4 7 0,.tip 3 6,.arm false 4 1 1,.tip 1 3]),
          ([4],.leaf [(2,1),(1,0),(2,3),(0,2),(-1,1)] [.arm false 1 0 1,.arm false 5 1 1,.tip 3 6,.arm true 4 12 0,.tip 1 4]),
          ([5],.leaf [(-3,3),(3,1),(4,-1),(2,0),(-4,4)] [.arm false 5 1 1,.tip 3 6,.arm true 4 4 6,.arm true 4 12 0,.tip 1 5]),
          ([6],.leaf [(0,1),(0,1)] [.arm false 1 0 1,.tip 1 6]),
          ([7],.leaf [(96,-32),(4,6),(1,0),(2,3),(3,3)] [.rad false,.arm false 5 9 1,.arm true 4 7 0,.tip 3 6,.tip 1 7])])]),
      ([7],.fork (.hit true 4) [
        ([0,1,2,3,4,5,6,8],.fork (.hit false 1) [
          ([0,1,2,4,5,6,7,8],.leaf [(1,0),(1,0)] [.tip 3 6,.arm false 1 0 3]),
          ([3],.fork (.far 1) [
            ([0],.leaf [(1,9),(1,0),(4,-1),(-1,2),(3,7)] [.tip 3 6,.arm false 4 6 0,.arm true 4 7 6,.arm false 1 3 1,.tip 1 0]),
            ([1],.leaf [(-1,1),(15,-4),(-4,4),(14,-3),(-4,11)] [.arm false 5 5 0,.tip 3 6,.arm true 4 7 6,.arm false 1 3 1,.tip 1 1]),
            ([2],.leaf [(32,64),(1,0),(0,2),(1,2),(4,1)] [.rad true,.arm false 5 5 0,.arm true 5 3 0,.tip 3 6,.tip 1 2]),
            ([3],.leaf [(0,32),(1,0),(1,0),(0,1),(0,1)] [.rad true,.arm false 5 1 1,.arm true 4 7 0,.tip 3 6,.tip 1 3]),
            ([4],.leaf [(1,0),(1,0)] [.arm false 1 2 1,.tip 1 4]),
            ([5],.leaf [(-1,1),(8,-2),(-2,2),(-1,5),(2,1)] [.arm false 5 1 1,.tip 3 6,.arm true 4 7 6,.arm false 1 2 1,.tip 1 5]),
            ([6],.leaf [(0,1),(0,1)] [.arm false 1 0 1,.tip 1 6]),
            ([7],.leaf [(0,4),(1,0),(4,-2),(2,3),(3,-1)] [.arm false 1 0 1,.arm false 5 1 1,.arm true 4 13 0,.tip 3 6,.tip 1 7])])]),
        ([7],.fork (.far 1) [
          ([0],.leaf [(1,0),(9,1),(0,2),(3,-1),(7,3)] [.arm true 5 3 0,.tip 3 6,.arm false 4 13 0,.arm true 4 6 0,.tip 1 0]),
          ([1],.leaf [(-2,2),(-1,5),(6,-3),(-2,4),(1,1)] [.arm false 5 5 0,.tip 3 6,.arm true 4 4 6,.arm true 4 12 0,.tip 1 1]),
          ([2],.leaf [(32,64),(1,0),(0,2),(1,2),(4,1)] [.rad true,.arm false 5 5 0,.arm true 5 3 0,.tip 3 6,.tip 1 2]),
          ([3],.leaf [(0,32),(1,0),(1,0),(0,1),(0,1)] [.rad true,.arm false 5 1 1,.arm true 4 7 0,.tip 3 6,.tip 1 3]),
          ([4],.leaf [(2,1),(1,0),(2,3),(0,2),(-1,1)] [.arm false 1 0 1,.arm false 5 1 1,.tip 3 6,.arm true 4 12 0,.tip 1 4]),
          ([5],.leaf [(-3,3),(3,1),(4,-1),(2,0),(-4,4)] [.arm false 5 1 1,.tip 3 6,.arm true 4 4 6,.arm true 4 12 0,.tip 1 5]),
          ([6],.leaf [(0,1),(0,1)] [.arm false 1 0 1,.tip 1 6]),
          ([7],.leaf [(0,4),(1,0),(4,-2),(2,3),(3,-1)] [.arm false 1 0 1,.arm false 5 1 1,.arm true 4 13 0,.tip 3 6,.tip 1 7])])])]),
    ([7],.leaf [(-1,2),(-1,2),(-2,4)] [.arm false 5 1 1,.arm true 4 7 0,.tip 3 7])]

theorem ok51 : verify 5 1 6 init case51 = true := by decide +kernel

end Oct.One
#print axioms Oct.One.ok51
