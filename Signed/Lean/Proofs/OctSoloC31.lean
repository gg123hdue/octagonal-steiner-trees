import OctSoloVerify

/-! Exact one-block certificate, relative orientation 3, site 1. -/
set_option autoImplicit false
set_option maxHeartbeats 180000000
set_option maxRecDepth 40000
namespace Oct.One

def case31 : Plan :=
  .fork (.far 2) [
    ([0],.leaf [(16,0),(1,0),(1,0)] [.rad true,.arm true 0 0 1,.tip 2 0]),
    ([1],.fork (.far 5) [
      ([0],.leaf [(0,1),(4,-1),(3,1),(7,0),(0,1)] [.arm false 4 6 5,.arm false 0 7 5,.arm true 0 1 5,.tip 2 1,.tip 5 0]),
      ([1],.leaf [(1,0),(1,0),(3,-1),(-1,1)] [.arm false 0 7 5,.arm true 0 1 5,.tip 2 1,.tip 5 1]),
      ([2],.leaf [(-32,48),(0,1),(1,0),(1,0)] [.rad true,.arm true 0 0 1,.tip 2 1,.tip 5 2]),
      ([3],.leaf [(2,-1),(-1,1),(8,-2),(6,1),(1,2)] [.arm false 5 4 1,.arm true 0 0 1,.arm true 0 9 5,.tip 2 1,.tip 5 3]),
      ([4],.leaf [(8,1),(1,3),(4,2),(5,9),(0,3)] [.arm false 0 3 4,.arm true 0 1 5,.arm true 0 9 5,.tip 2 1,.tip 5 4]),
      ([5],.leaf [(0,2),(1,1),(1,2),(0,1)] [.arm false 0 14 5,.arm true 0 1 5,.tip 2 1,.tip 5 5]),
      ([6],.leaf [(-2,4),(3,-1),(2,2),(12,-2),(-3,3)] [.arm false 0 3 4,.arm true 0 1 5,.arm true 0 9 5,.tip 2 1,.tip 5 6]),
      ([7],.leaf [(2,1),(1,0),(4,2),(11,0),(6,-3)] [.arm false 0 3 4,.arm true 0 1 5,.arm true 0 9 5,.tip 2 1,.tip 5 7])]),
    ([2],.leaf [(-32,64),(1,0),(2,1),(3,1)] [.rad false,.arm false 5 4 1,.arm true 4 2 0,.tip 2 2]),
    ([3],.leaf [(160,16),(3,1),(3,1),(6,2)] [.rad false,.arm false 5 5 1,.arm true 4 3 0,.tip 2 3]),
    ([4],.fork (.far 4) [
      ([0],.leaf [(8,0),(-2,2),(3,0),(2,9),(11,2)] [.arm false 0 14 5,.arm true 0 1 5,.arm true 1 5 5,.tip 2 4,.tip 4 0]),
      ([1],.leaf [(0,80),(4,4),(2,1),(5,3),(5,3)] [.rad true,.arm false 0 3 4,.arm true 1 5 5,.tip 2 4,.tip 4 1]),
      ([2],.leaf [(-3,3),(6,-2),(-12,10),(2,9),(-1,12)] [.arm false 5 5 1,.arm true 0 9 5,.arm true 5 13 0,.tip 2 4,.tip 4 2]),
      ([3],.leaf [(9,2),(-4,6),(4,16),(14,9),(23,11)] [.arm false 5 5 1,.arm true 0 9 5,.arm true 5 13 0,.tip 2 4,.tip 4 3]),
      ([4],.leaf [(0,1),(0,1)] [.arm false 0 2 4,.tip 4 4]),
      ([5],.leaf [(-32,64),(0,2),(1,0),(1,2)] [.rad true,.arm false 0 3 4,.arm true 1 5 5,.tip 4 5]),
      ([6],.fork (.hit false 1) [
        ([0,1,2,3,4,5,7,8],.leaf [(0,1),(0,1)] [.tip 2 4,.arm false 1 2 2]),
        ([6],.leaf [(1,0),(1,0)] [.tip 4 6,.arm false 1 0 4])]),
      ([7],.fork (.hit true 5) [
        ([0,1,2,3,4,5,6,8],.leaf [(-1,2),(2,2),(0,2),(-1,8),(-4,8)] [.arm false 5 5 1,.arm false 1 8 0,.tip 2 4,.tip 4 7,.arm true 5 7 6]),
        ([7],.leaf [(5,-1),(2,-1),(4,5),(13,-3),(-12,18)] [.arm false 5 1 0,.arm false 5 5 1,.tip 2 4,.tip 4 7,.arm true 5 12 0])])]),
    ([5],.fork (.far 4) [
      ([0],.leaf [(5,1),(5,1),(2,5),(2,5)] [.arm false 0 7 5,.arm true 0 1 5,.tip 2 5,.tip 4 0]),
      ([1],.leaf [(-8,18),(9,-3),(-2,5),(-6,14),(5,6)] [.arm false 0 14 5,.arm true 0 1 5,.arm true 1 5 5,.tip 2 5,.tip 4 1]),
      ([2],.leaf [(-32,48),(1,2),(10,6),(12,10),(15,9)] [.rad false,.arm false 4 6 5,.arm true 0 9 5,.tip 2 5,.tip 4 2]),
      ([3],.leaf [(-3,6),(16,-4),(16,-4),(10,4),(7,10)] [.arm false 5 5 1,.arm true 0 9 5,.arm true 5 13 0,.tip 2 5,.tip 4 3]),
      ([4],.leaf [(0,1),(0,1)] [.arm false 0 2 4,.tip 4 4]),
      ([5],.leaf [(4,6),(3,1),(6,2),(1,5)] [.arm false 0 3 4,.arm true 1 5 5,.tip 2 5,.tip 4 5]),
      ([6],.fork (.hit true 5) [
        ([0,1,2,3,4,5,7,8],.fork (.hit true 5) [
          ([0,1,2,3,4,5,8],.fork (.hit false 1) [
            ([0,1,2,3,4,5,7,8],.leaf [(1,0),(8,-2),(9,2),(4,0),(0,9)] [.arm false 5 5 1,.tip 2 5,.tip 4 6,.arm true 5 7 6,.arm false 1 2 2]),
            ([6],.leaf [(1,0),(1,0)] [.tip 4 6,.arm false 1 0 4])]),
          ([7],.leaf [(1,1),(2,2),(3,1),(0,1),(4,0)] [.arm false 0 3 4,.tip 2 5,.tip 4 6,.arm true 5 4 6,.arm true 5 12 0])]),
        ([6],.leaf [(1,2),(0,1),(4,0),(-1,2)] [.arm false 0 2 4,.tip 2 5,.tip 4 6,.arm true 5 7 4])]),
      ([7],.fork (.hit true 5) [
        ([0,1,2,3,4,5,6,8],.leaf [(-3,4),(0,2),(-2,4),(-1,3),(6,-4)] [.arm false 0 3 4,.tip 2 5,.tip 4 7,.arm true 5 7 6,.arm true 5 13 2]),
        ([7],.leaf [(-5,6),(18,-10),(10,4),(15,1),(-8,18)] [.arm false 5 5 1,.arm true 0 9 5,.tip 2 5,.tip 4 7,.arm true 5 12 0])])]),
    ([6],.fork (.far 0) [
      ([0],.leaf [(4,-1),(1,0),(-4,6),(6,4),(5,2)] [.arm false 0 3 4,.arm false 5 5 1,.arm true 5 13 0,.tip 2 6,.tip 0 0]),
      ([1],.leaf [(3,2),(10,30),(8,4),(36,20),(-3,10)] [.arm false 5 5 1,.arm false 1 8 0,.arm true 5 13 0,.tip 2 6,.tip 0 1]),
      ([2],.leaf [(48,144),(1,1),(4,2),(5,3),(6,5)] [.rad true,.arm false 5 5 1,.arm true 4 3 0,.tip 2 6,.tip 0 2]),
      ([3],.leaf [(0,128),(1,4),(1,0),(4,1),(4,1)] [.rad false,.arm false 5 1 0,.arm true 5 7 0,.tip 2 6,.tip 0 3]),
      ([4],.fork (.hit false 1) [
        ([0,1,2,3,4,5,6,8],.leaf [(1,0),(1,0)] [.tip 2 6,.arm false 1 0 6]),
        ([7],.leaf [(1,0),(1,0)] [.tip 0 4,.arm false 1 2 0])]),
      ([5],.leaf [(3,2),(56,4),(8,4),(36,20),(-3,10)] [.arm false 5 5 1,.arm false 1 8 0,.arm true 5 13 0,.tip 2 6,.tip 0 5]),
      ([6],.leaf [(1,0),(1,0)] [.arm false 1 0 0,.tip 0 6]),
      ([7],.leaf [(2,7),(1,1),(0,2),(2,8),(1,2)] [.arm false 1 0 0,.arm false 5 1 0,.arm true 5 13 0,.tip 2 6,.tip 0 7])]),
    ([7],.leaf [(0,16),(1,0),(1,0),(2,0)] [.rad true,.arm false 5 1 0,.arm true 5 7 0,.tip 2 7])]

theorem ok31 : verify 3 1 6 init case31 = true := by decide +kernel

end Oct.One
#print axioms Oct.One.ok31
