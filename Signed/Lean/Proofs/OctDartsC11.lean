import OctDartsVerify

/-! Directional certificate, relative orientation 1, site 1. -/
set_option autoImplicit false
set_option maxHeartbeats 180000000
set_option maxRecDepth 40000
namespace Oct.One.Darts

def case11 : Plan :=
  .fork (.far 0) [
    ([0],.leaf [(10000,0),(10000,0)] [.arm true 1 0 1,.tip 0 0]),
    ([1],.leaf [(320000,0),(30000,20000),(20000,20000),(50000,40000)] [.rad false,.arm false 0 7 4,.arm true 1 1 5,.tip 0 1]),
    ([2],.leaf [(10000,0),(10000,0)] [.arm true 0 2 0,.tip 0 2]),
    ([3],.fork (.far 1) [
      ([0],.leaf [(0,10000),(10000,0),(10000,0)] [.arm true 0 2 0,.tip 0 3,.tip 1 0]),
      ([1],.leaf [(-20000,40000),(80000,20000),(30000,0),(30000,70000),(60000,0)] [.arm false 5 10 5,.arm true 0 2 0,.arm true 5 4 5,.tip 0 3,.tip 1 1]),
      ([2],.leaf [(0,160000),(10000,0),(10000,0)] [.rad true,.arm true 0 2 0,.tip 1 2]),
      ([3],.leaf [(10000,0),(0,20000),(-10000,20000),(20000,0)] [.arm false 5 5 5,.arm true 0 3 0,.tip 0 3,.tip 1 3]),
      ([4],.leaf [(-20000,40000),(20000,0),(0,10000),(30000,20000),(30000,20000)] [.arm false 5 10 5,.arm true 5 4 5,.arm true 4 6 4,.tip 0 3,.tip 1 4]),
      ([5],.leaf [(-20000,40000),(20000,20000),(30000,0),(30000,40000),(0,30000)] [.arm false 5 10 5,.arm true 0 2 0,.arm true 5 4 5,.tip 0 3,.tip 1 5]),
      ([6],.leaf [(40000,0),(20000,10000),(120000,-80000),(-30000,60000),(30000,20000)] [.arm false 5 1 1,.arm true 4 7 0,.arm true 4 13 0,.tip 0 3,.tip 1 6]),
      ([7],.leaf [(-20000,40000),(120000,-50000),(20000,0),(110000,-30000),(10000,20000)] [.arm false 5 10 5,.arm true 0 3 0,.arm true 4 7 0,.tip 0 3,.tip 1 7])]),
    ([4],.leaf [(10000,0),(10000,0)] [.arm false 0 2 0,.tip 0 4]),
    ([5],.leaf [(0,160000),(10000,0),(10000,0)] [.rad false,.arm false 0 3 0,.tip 0 5]),
    ([6],.leaf [(10000,0),(10000,0)] [.arm false 1 0 1,.tip 0 6]),
    ([7],.fork (.far 1) [
      ([0],.leaf [(10000,0),(10000,0),(0,10000)] [.arm true 0 2 0,.tip 0 7,.tip 1 0]),
      ([1],.leaf [(80000,-20000),(10000,10000),(0,30000),(30000,70000),(0,60000)] [.arm false 5 10 5,.arm true 0 2 0,.arm true 5 4 5,.tip 0 7,.tip 1 1]),
      ([2],.leaf [(0,10000),(30000,-20000),(40000,0),(10000,20000),(40000,0)] [.arm false 5 5 5,.arm true 0 2 0,.arm true 0 3 0,.tip 0 7,.tip 1 2]),
      ([3],.leaf [(960000,160000),(60000,40000),(90000,60000),(120000,80000),(30000,20000)] [.rad true,.arm false 5 10 5,.arm true 4 7 0,.tip 0 7,.tip 1 3]),
      ([4],.leaf [(40000,-20000),(-10000,20000),(0,10000),(-20000,40000),(-10000,20000)] [.arm false 1 0 1,.arm false 5 1 1,.arm true 4 6 4,.tip 0 7,.tip 1 4]),
      ([5],.leaf [(50000,0),(-20000,20000),(20000,20000),(80000,30000),(30000,10000)] [.arm false 5 1 1,.arm false 5 10 5,.arm true 4 6 4,.tip 0 7,.tip 1 5]),
      ([6],.leaf [(10000,0),(10000,0)] [.arm false 1 0 1,.tip 1 6]),
      ([7],.leaf [(10000,0),(10000,0),(-10000,20000),(30000,-20000)] [.arm false 5 1 1,.arm true 4 7 0,.tip 0 7,.tip 1 7])])]

theorem ok11 : verify 1 1 3 init case11 = true := by decide +kernel

end Oct.One.Darts
#print axioms Oct.One.Darts.ok11
