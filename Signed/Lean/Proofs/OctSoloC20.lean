import OctSoloVerify

/-! Exact one-block certificate, relative orientation 2, site 0. -/
set_option autoImplicit false
set_option maxHeartbeats 180000000
set_option maxRecDepth 40000
namespace Oct.One

def case20 : Plan :=
  .fork (.far 4) [
    ([0],.leaf [(96,-16),(4,2),(1,1),(5,3)] [.rad false,.arm false 4 6 5,.arm true 0 0 1,.tip 4 0]),
    ([1],.leaf [(-1,2),(-1,2)] [.arm false 0 7 4,.tip 4 1]),
    ([2],.leaf [(32,0),(1,0),(1,0)] [.rad true,.arm true 0 2 0,.tip 4 2]),
    ([3],.leaf [(0,1),(0,1)] [.arm true 4 3 0,.tip 4 3]),
    ([4],.fork (.hit false 0) [
      ([0,1,2,3,4,5,7,8],.fork (.far 2) [
        ([0],.leaf [(1,0),(1,2),(0,4),(5,0),(5,2)] [.arm false 5 5 1,.arm true 0 0 1,.tip 4 4,.arm false 0 3 2,.tip 2 0]),
        ([1],.leaf [(-2,2),(1,2),(10,1),(-1,10),(6,0)] [.arm false 5 5 1,.arm true 5 6 4,.tip 4 4,.arm false 0 3 2,.tip 2 1]),
        ([2],.leaf [(1,0),(1,2),(8,-4),(-8,14),(-4,13)] [.arm false 5 5 1,.arm true 0 0 1,.arm true 5 13 0,.tip 4 4,.tip 2 2]),
        ([3],.leaf [(64,0),(1,0),(2,1),(3,2),(2,2)] [.rad true,.arm false 5 1 0,.arm true 5 6 4,.tip 4 4,.tip 2 3]),
        ([4],.fork (.far 0) [
          ([0],.leaf [(-8,6),(-2,3),(-1,5),(-2,7),(9,-4)] [.arm false 5 5 1,.arm true 5 6 4,.arm false 0 3 2,.tip 2 4,.tip 0 0]),
          ([1],.leaf [(10,-6),(7,0),(19,4),(10,8),(10,1)] [.arm false 5 5 1,.arm true 5 6 4,.arm false 0 3 2,.tip 2 4,.tip 0 1]),
          ([2],.leaf [(-2,2),(1,2),(-1,4),(14,2),(10,1)] [.arm false 5 5 1,.arm true 5 6 4,.arm false 0 3 2,.tip 2 4,.tip 0 2]),
          ([3],.leaf [(0,32),(-1,1),(0,1),(1,1),(2,0)] [.rad true,.arm false 5 1 0,.arm true 5 6 4,.tip 4 4,.tip 0 3]),
          ([4],.leaf [(1,0),(1,0)] [.arm false 0 2 0,.tip 0 4]),
          ([5],.fork (.hit false 0) [
            ([0,1,2,3,4,5,8],.leaf [(1,0),(1,0)] [.tip 2 4,.arm false 0 2 6]),
            ([7],.leaf [(1,0),(1,0)] [.tip 0 5,.arm false 0 3 0])]),
          ([6],.leaf [(2,2),(0,2),(1,4),(2,6),(3,6)] [.arm false 1 0 0,.arm true 5 12 4,.tip 4 4,.arm false 0 8 0,.tip 0 6]),
          ([7],.leaf [(64,0),(4,-2),(0,1),(-1,2),(-1,2)] [.rad true,.arm false 1 0 0,.arm true 5 6 4,.tip 4 4,.tip 0 7])]),
        ([5],.leaf [(0,1),(0,1)] [.arm false 0 3 2,.tip 2 5]),
        ([6],.leaf [(0,4),(4,2),(3,0),(6,0),(7,6)] [.arm false 1 0 0,.arm true 5 6 4,.tip 4 4,.arm false 0 8 0,.tip 2 6]),
        ([7],.leaf [(48,-16),(0,2),(2,1),(3,1),(3,1)] [.rad true,.arm false 1 0 0,.arm true 5 6 4,.tip 4 4,.tip 2 7])]),
      ([6],.leaf [(1,0),(1,0)] [.tip 4 4,.arm false 0 2 4])]),
    ([5],.leaf [(0,1),(0,1)] [.arm false 0 3 4,.tip 4 5]),
    ([6],.fork (.far 0) [
      ([0],.leaf [(0,4),(-16,16),(12,10),(15,13),(-5,7)] [.arm false 5 5 1,.arm false 0 15 0,.arm true 5 6 4,.tip 4 6,.tip 0 0]),
      ([1],.fork (.hit true 5) [
        ([0,1,2,3,4,5,7,8],.leaf [(-2,2),(14,-8),(3,5),(-5,5),(2,4)] [.arm false 5 5 1,.arm false 0 15 0,.tip 4 6,.tip 0 1,.arm true 5 6 2]),
        ([6],.leaf [(22,-12),(0,2),(3,7),(-5,5),(8,0)] [.arm false 0 15 0,.arm true 5 6 4,.tip 4 6,.tip 0 1,.arm true 5 13 4])]),
      ([2],.leaf [(-1,1),(3,-1),(14,0),(3,9),(9,-1)] [.arm false 5 5 1,.arm true 0 0 1,.arm true 5 13 0,.tip 4 6,.tip 0 2]),
      ([3],.leaf [(0,64),(0,1),(2,2),(3,1),(3,1)] [.rad false,.arm false 5 1 0,.arm true 4 7 0,.tip 4 6,.tip 0 3]),
      ([4],.leaf [(1,0),(1,0)] [.arm false 0 2 0,.tip 0 4]),
      ([5],.fork (.hit false 0) [
        ([0,1,2,3,4,5,6,8],.fork (.hit true 5) [
          ([0,1,2,3,4,5,7,8],.leaf [(-6,5),(1,7),(-5,5),(4,0),(-4,8)] [.arm false 5 1 0,.tip 4 6,.tip 0 5,.arm false 0 2 6,.arm true 5 6 2]),
          ([6],.leaf [(-1,2),(1,6),(0,1),(6,-1),(8,-2)] [.arm true 5 6 4,.tip 4 6,.tip 0 5,.arm false 0 2 6,.arm true 5 13 4])]),
        ([7],.leaf [(1,0),(1,0)] [.tip 0 5,.arm false 0 3 0])]),
      ([6],.leaf [(0,4),(4,2),(5,3),(-1,3)] [.arm false 1 0 0,.arm true 5 6 4,.tip 4 6,.tip 0 6]),
      ([7],.leaf [(-32,64),(1,0),(1,0)] [.rad true,.arm true 4 7 0,.tip 0 7])]),
    ([7],.leaf [(-1,2),(-1,2)] [.arm true 4 7 0,.tip 4 7])]

theorem ok20 : verify 2 0 6 init case20 = true := by decide +kernel

end Oct.One
#print axioms Oct.One.ok20
