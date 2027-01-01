import OctSoloVerify

/-! Exact one-block certificate, relative orientation 5, site 2. -/
set_option autoImplicit false
set_option maxHeartbeats 180000000
set_option maxRecDepth 40000
namespace Oct.One

def case52 : Plan :=
  .fork (.far 4) [
    ([0],.leaf [(64,-16),(2,1),(1,0),(3,1)] [.rad true,.arm false 4 6 4,.arm true 1 0 1,.tip 4 0]),
    ([1],.leaf [(-16,32),(-1,2),(-1,2)] [.rad false,.arm false 0 7 4,.tip 4 1]),
    ([2],.leaf [(-1,2),(-1,2),(-2,4)] [.arm false 5 4 0,.arm true 5 2 0,.tip 4 2]),
    ([3],.fork (.far 2) [
      ([0],.leaf [(2,-1),(-2,4),(3,0),(1,2),(0,4)] [.arm false 5 4 0,.arm false 4 12 0,.arm true 5 2 0,.tip 4 3,.tip 2 0]),
      ([1],.fork (.hit true 4) [
        ([0,1,2,3,4,5,6,8],.fork (.hit false 4) [
          ([0,1,2,3,4,5,6,8],.leaf [(18,-8),(9,3),(9,-1),(-1,6),(7,0)] [.arm true 1 9 5,.tip 4 3,.tip 2 1,.arm true 4 7 6,.arm false 4 4 6]),
          ([7],.leaf [(3,-2),(6,-4),(3,1),(4,4),(-6,10)] [.arm false 5 1 1,.arm false 5 5 0,.tip 4 3,.tip 2 1,.arm false 4 13 0])]),
        ([7],.fork (.hit false 4) [
          ([0,1,2,3,4,5,6,8],.leaf [(-4,9),(-2,7),(3,6),(-14,13),(2,3)] [.arm true 1 9 5,.tip 4 3,.tip 2 1,.arm true 4 12 0,.arm false 4 4 6]),
          ([7],.leaf [(0,2),(2,3),(-4,3),(1,0),(0,3)] [.tip 4 3,.tip 2 1,.arm true 4 12 0,.arm false 4 6 0,.arm false 4 13 0])])]),
      ([2],.leaf [(-32,64),(-1,2),(-1,2),(-2,4)] [.rad true,.arm false 5 4 0,.arm true 5 2 0,.tip 2 2]),
      ([3],.leaf [(2,0),(2,1),(1,2),(3,-1)] [.arm false 5 5 0,.arm true 5 3 0,.tip 4 3,.tip 2 3]),
      ([4],.fork (.hit true 4) [
        ([0,1,2,3,4,5,6,8],.leaf [(-2,3),(0,1),(14,-4),(-5,6),(-2,7)] [.arm false 4 12 0,.arm true 1 9 5,.tip 4 3,.tip 2 4,.arm true 4 7 6]),
        ([7],.leaf [(2,0),(5,-1),(2,3),(3,2),(6,-4)] [.arm true 1 9 5,.tip 4 3,.tip 2 4,.arm true 4 6 0,.arm true 4 12 0])]),
      ([5],.fork (.hit true 4) [
        ([0,1,2,3,4,5,6,8],.fork (.hit false 4) [
          ([0,1,2,3,4,5,6,8],.leaf [(-2,4),(15,-2),(-1,2),(-4,8),(-2,4)] [.arm true 5 2 0,.tip 4 3,.tip 2 5,.arm true 4 7 6,.arm false 4 4 6]),
          ([7],.leaf [(-1,1),(1,6),(-2,6),(4,2),(6,0)] [.arm false 5 1 1,.tip 4 3,.tip 2 5,.arm true 4 7 6,.arm false 4 13 0])]),
        ([7],.fork (.hit false 4) [
          ([0,1,2,3,4,5,6,8],.leaf [(4,2),(1,6),(3,2),(-4,8),(2,0)] [.arm true 5 2 0,.tip 4 3,.tip 2 5,.arm true 4 12 0,.arm false 4 4 6]),
          ([7],.leaf [(1,3),(1,5),(2,2),(2,0),(4,0)] [.tip 4 3,.tip 2 5,.arm true 4 6 0,.arm false 4 7 6,.arm false 4 13 0])])]),
      ([6],.leaf [(1,0),(2,0),(2,2),(1,2),(2,3)] [.arm false 5 1 1,.arm true 4 7 0,.arm true 4 13 0,.tip 4 3,.tip 2 6]),
      ([7],.leaf [(-32,48),(1,0),(2,1),(1,0),(2,1)] [.rad true,.arm false 5 5 0,.arm true 4 7 0,.tip 4 3,.tip 2 7])]),
    ([4],.leaf [(-1,2),(-1,2),(-2,4)] [.arm false 0 2 5,.arm true 0 4 5,.tip 4 4]),
    ([5],.leaf [(-32,48),(0,2),(1,0),(1,2)] [.rad false,.arm false 0 3 5,.arm true 0 5 5,.tip 4 5]),
    ([6],.fork (.hit true 1) [
      ([0,1,2,3,4,5,6,7],.fork (.far 3) [
        ([0],.fork (.hit false 1) [
          ([0,1,2,3,4,5,6,7],.fork (.hit true 4) [
            ([0,1,2,3,4,5,6,8],.leaf [(9,0),(-1,2),(8,-4),(2,0),(2,4)] [.tip 4 6,.arm true 1 1 9,.tip 3 0,.arm false 1 2 9,.arm true 4 13 2]),
            ([7],.leaf [(2,-1),(2,-1),(7,0),(3,-1),(4,1)] [.arm true 5 3 0,.arm true 0 5 5,.tip 4 6,.tip 3 0,.arm true 4 6 0])]),
          ([8],.leaf [(-1,6),(4,0),(-3,6),(2,0),(4,0)] [.tip 4 6,.arm true 1 1 9,.tip 3 0,.arm false 1 1 9,.arm false 1 9 5])]),
        ([1],.fork (.hit false 1) [
          ([0,1,2,3,4,5,6,7],.leaf [(14,-2),(7,6),(1,3),(1,4),(7,0)] [.arm true 4 13 0,.tip 4 6,.arm true 1 1 9,.tip 3 1,.arm false 1 2 9]),
          ([8],.leaf [(3,4),(14,3),(2,2),(5,-2),(2,4)] [.arm true 0 4 5,.tip 4 6,.tip 3 1,.arm false 1 0 5,.arm false 1 9 5])]),
        ([2],.fork (.hit false 1) [
          ([0,1,2,3,4,5,6,7],.fork (.hit true 4) [
            ([0,1,2,3,4,5,6,8],.leaf [(20,2),(3,1),(0,8),(2,2),(5,11)] [.tip 4 6,.arm true 1 1 9,.tip 3 2,.arm false 1 2 9,.arm true 4 7 6]),
            ([7],.leaf [(7,-2),(17,1),(-4,7),(10,3)] [.arm true 5 3 0,.tip 4 6,.tip 3 2,.arm true 4 6 0])]),
          ([8],.leaf [(-1,1),(2,0),(5,3),(4,1),(2,4)] [.arm true 5 3 0,.arm true 0 5 5,.tip 4 6,.tip 3 2,.arm false 1 1 9])]),
        ([3],.leaf [(-13,10),(16,2),(9,5),(-12,14)] [.arm false 5 5 0,.arm true 4 13 0,.tip 4 6,.tip 3 3]),
        ([4],.leaf [(-1,2),(-1,2),(-2,4)] [.arm false 0 2 5,.arm true 1 4 4,.tip 3 4]),
        ([5],.leaf [(2,8),(3,6),(8,7),(-2,3),(13,1)] [.arm false 1 8 5,.arm true 0 4 5,.tip 4 6,.arm true 1 1 9,.tip 3 5]),
        ([6],.leaf [(0,1),(2,2),(3,1),(-1,2)] [.arm false 1 0 1,.arm true 4 6 4,.tip 4 6,.tip 3 6]),
        ([7],.leaf [(160,16),(1,0),(6,6),(3,3),(4,3)] [.rad true,.arm false 5 1 1,.arm true 4 13 0,.tip 4 6,.tip 3 7])]),
      ([8],.fork (.far 3) [
        ([0],.leaf [(4,-2),(2,1),(7,-2),(8,0),(9,-1)] [.arm false 1 8 5,.arm true 0 4 5,.tip 4 6,.arm true 1 8 5,.tip 3 0]),
        ([1],.fork (.hit false 1) [
          ([0,1,2,3,4,5,6,7],.leaf [(15,8),(13,17),(-2,18),(26,6),(10,7)] [.arm true 0 4 5,.tip 4 6,.arm true 1 8 5,.tip 3 1,.arm false 1 2 9]),
          ([8],.leaf [(3,4),(14,3),(2,2),(5,-2),(2,4)] [.arm true 0 4 5,.tip 4 6,.tip 3 1,.arm false 1 0 5,.arm false 1 9 5])]),
        ([2],.leaf [(3,-2),(6,-2),(3,0),(2,0),(0,2)] [.arm true 5 3 0,.arm true 4 13 0,.tip 4 6,.arm true 1 8 5,.tip 3 2]),
        ([3],.leaf [(-1,1),(6,2),(5,2),(-4,3),(-2,4)] [.arm false 5 1 1,.arm true 4 13 0,.tip 4 6,.arm true 1 3 9,.tip 3 3]),
        ([4],.leaf [(3,0),(1,0),(2,3),(2,3),(4,0)] [.arm false 0 2 5,.arm true 0 4 5,.arm true 4 6 4,.tip 4 6,.tip 3 4]),
        ([5],.leaf [(0,5),(2,4),(5,4),(8,-5),(9,-1)] [.arm false 1 8 5,.arm true 0 4 5,.tip 4 6,.arm true 1 8 5,.tip 3 5]),
        ([6],.leaf [(0,1),(2,2),(3,1),(-1,2)] [.arm false 1 0 1,.arm true 4 6 4,.tip 4 6,.tip 3 6]),
        ([7],.leaf [(5,-3),(0,14),(7,7),(2,3),(0,7)] [.arm false 1 0 1,.arm true 4 13 0,.tip 4 6,.arm true 1 6 9,.tip 3 7])])]),
    ([7],.fork (.far 2) [
      ([0],.leaf [(20,0),(3,4),(10,-4),(8,6),(23,11)] [.arm false 4 12 0,.arm true 5 2 0,.arm true 1 9 5,.tip 4 7,.tip 2 0]),
      ([1],.fork (.hit true 4) [
        ([0,1,2,3,4,5,6,8],.leaf [(-1,2),(-1,2)] [.tip 4 7,.arm true 4 7 6]),
        ([7],.leaf [(5,-3),(3,1),(-2,6),(-1,4),(13,-5)] [.arm false 4 12 0,.arm true 5 2 0,.tip 4 7,.tip 2 1,.arm true 4 12 0])]),
      ([2],.leaf [(48,-16),(2,2),(4,3),(5,3),(5,3)] [.rad true,.arm false 5 5 0,.arm true 5 3 0,.tip 4 7,.tip 2 2]),
      ([3],.leaf [(1,1),(0,1),(4,1),(4,1),(1,2)] [.arm false 5 5 0,.arm true 5 3 0,.arm true 4 7 0,.tip 4 7,.tip 2 3]),
      ([4],.fork (.hit true 4) [
        ([0,1,2,3,4,5,6,8],.leaf [(-1,2),(-1,2)] [.tip 4 7,.arm true 4 7 6]),
        ([7],.leaf [(1,1),(6,-1),(4,4),(3,3),(-8,8)] [.arm true 0 5 5,.tip 4 7,.tip 2 4,.arm true 4 6 0,.arm true 4 12 0])]),
      ([5],.fork (.hit true 4) [
        ([0,1,2,3,4,5,6,8],.leaf [(-1,2),(-1,2)] [.tip 4 7,.arm true 4 7 6]),
        ([7],.leaf [(1,0),(2,0),(1,0),(0,1),(-2,2)] [.arm true 5 2 0,.tip 4 7,.tip 2 5,.arm true 4 6 0,.arm true 4 12 0])]),
      ([6],.leaf [(0,16),(1,1),(8,6),(4,3),(5,4)] [.rad false,.arm false 1 0 1,.arm true 4 13 0,.tip 4 7,.tip 2 6]),
      ([7],.leaf [(-1,2),(-3,6),(-2,4),(-2,4)] [.arm false 5 1 1,.arm true 4 7 0,.tip 4 7,.tip 2 7])])]

theorem ok52 : verify 5 2 6 init case52 = true := by decide +kernel

end Oct.One
#print axioms Oct.One.ok52
