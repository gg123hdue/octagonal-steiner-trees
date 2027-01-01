import OctSoloVerify

/-! Exact one-block certificate, relative orientation 1, site 2. -/
set_option autoImplicit false
set_option maxHeartbeats 180000000
set_option maxRecDepth 40000
namespace Oct.One

def case12 : Plan :=
  .fork (.far 2) [
    ([0],.fork (.far 4) [
      ([0],.leaf [(2,3),(-1,2),(-2,4),(3,1)] [.arm false 4 6 4,.arm true 1 0 1,.tip 2 0,.tip 4 0]),
      ([1],.leaf [(3,1),(8,-2),(-1,2),(4,-1),(6,2)] [.arm false 0 7 4,.arm false 0 13 4,.arm true 1 1 5,.tip 2 0,.tip 4 1]),
      ([2],.leaf [(160,16),(3,1),(3,1),(6,2)] [.rad true,.arm false 5 4 5,.arm true 0 2 0,.tip 4 2]),
      ([3],.leaf [(-1,2),(-1,2),(4,-1),(4,-1)] [.arm false 5 4 5,.arm true 0 2 0,.tip 2 0,.tip 4 3]),
      ([4],.leaf [(-2,8),(1,1),(5,0),(8,4),(2,3)] [.arm false 0 14 0,.arm true 1 0 1,.arm true 0 2 0,.tip 2 0,.tip 4 4]),
      ([5],.leaf [(3,0),(6,2),(0,6),(4,6),(7,4)] [.arm false 0 7 4,.arm false 0 14 0,.arm true 1 9 5,.tip 2 0,.tip 4 5]),
      ([6],.leaf [(10,-6),(-28,28),(15,-2),(24,-1),(9,1)] [.arm false 5 10 5,.arm false 0 14 0,.arm true 0 2 0,.tip 2 0,.tip 4 6]),
      ([7],.leaf [(-16,18),(9,5),(9,-6),(14,9),(10,12)] [.arm false 5 10 5,.arm true 0 2 0,.arm true 5 4 5,.tip 2 0,.tip 4 7])]),
    ([1],.leaf [(16,0),(4,3),(1,1),(5,4)] [.rad false,.arm false 0 7 4,.arm true 1 1 5,.tip 2 1]),
    ([2],.fork (.far 4) [
      ([0],.leaf [(-2,2),(-1,2),(0,1),(-2,3),(-1,2)] [.arm false 5 4 5,.arm false 4 6 4,.arm true 0 2 0,.tip 2 2,.tip 4 0]),
      ([1],.leaf [(1,2),(4,-1),(1,1),(3,1),(7,0)] [.arm false 4 6 4,.arm false 0 7 4,.arm true 1 0 1,.tip 2 2,.tip 4 1]),
      ([2],.leaf [(2,3),(2,3),(1,5),(3,1)] [.arm false 5 4 5,.arm true 0 2 0,.tip 2 2,.tip 4 2]),
      ([3],.leaf [(-2,3),(-1,2),(0,4),(-2,7),(-1,2)] [.arm false 5 4 5,.arm false 5 5 5,.arm true 0 2 0,.tip 2 2,.tip 4 3]),
      ([4],.leaf [(8,-2),(8,-2),(2,8),(7,10),(5,2)] [.arm false 5 10 5,.arm false 0 14 0,.arm true 0 2 0,.tip 2 2,.tip 4 4]),
      ([5],.leaf [(-6,6),(-1,1),(3,-1),(2,1),(2,1)] [.arm false 0 14 0,.arm true 1 0 1,.arm true 0 2 0,.tip 2 2,.tip 4 5]),
      ([6],.leaf [(-12,14),(-10,8),(19,-3),(24,-1),(5,2)] [.arm false 5 10 5,.arm false 0 14 0,.arm true 0 2 0,.tip 2 2,.tip 4 6]),
      ([7],.leaf [(0,10),(10,3),(4,4),(19,5),(9,7)] [.arm false 5 10 5,.arm true 0 2 0,.arm true 0 3 0,.tip 2 2,.tip 4 7])]),
    ([3],.fork (.far 5) [
      ([0],.leaf [(-64,128),(7,3),(3,3),(6,5),(6,5)] [.rad false,.arm false 5 4 5,.arm true 0 2 0,.tip 2 3,.tip 5 0]),
      ([1],.leaf [(-5,7),(10,-2),(9,9),(18,15),(4,10)] [.arm false 5 5 5,.arm false 5 10 5,.arm true 0 2 0,.tip 2 3,.tip 5 1]),
      ([2],.leaf [(0,112),(-1,2),(-1,2),(-2,4)] [.rad true,.arm false 5 4 5,.arm true 0 2 0,.tip 5 2]),
      ([3],.leaf [(0,3),(3,3),(4,4),(-1,2)] [.arm false 5 5 5,.arm true 0 3 0,.tip 2 3,.tip 5 3]),
      ([4],.leaf [(-8,11),(9,2),(14,-1),(13,8),(-7,10)] [.arm false 5 10 5,.arm true 0 2 0,.arm true 4 13 0,.tip 2 3,.tip 5 4]),
      ([5],.leaf [(0,6),(-3,12),(42,-24),(-4,22),(-7,10)] [.arm false 5 10 5,.arm true 0 2 0,.arm true 4 13 0,.tip 2 3,.tip 5 5]),
      ([6],.leaf [(-6,8),(1,4),(32,-6),(2,11),(13,3)] [.arm false 5 10 5,.arm true 0 2 0,.arm true 4 13 0,.tip 2 3,.tip 5 6]),
      ([7],.leaf [(-16,32),(1,0),(2,1),(1,0),(2,1)] [.rad true,.arm false 5 5 5,.arm true 4 7 0,.tip 2 3,.tip 5 7])]),
    ([4],.leaf [(64,-16),(-1,2),(-1,2),(-2,4)] [.rad true,.arm false 0 2 0,.arm true 5 4 5,.tip 2 4]),
    ([5],.leaf [(64,-16),(3,0),(1,0),(4,0)] [.rad false,.arm false 0 3 0,.arm true 5 5 5,.tip 2 5]),
    ([6],.leaf [(64,-16),(-1,2),(-1,2),(-2,4)] [.rad false,.arm false 1 0 1,.arm true 4 6 4,.tip 2 6]),
    ([7],.leaf [(5,-1),(-2,2),(9,3),(-2,2),(14,3)] [.arm false 5 1 1,.arm false 5 10 5,.arm true 4 7 0,.arm true 4 13 0,.tip 2 7])]

theorem ok12 : verify 1 2 6 init case12 = true := by decide +kernel

end Oct.One
#print axioms Oct.One.ok12
