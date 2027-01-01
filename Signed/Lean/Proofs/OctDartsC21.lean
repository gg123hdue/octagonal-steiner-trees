import OctDartsVerify

/-! Directional certificate, relative orientation 2, site 1. -/
set_option autoImplicit false
set_option maxHeartbeats 180000000
set_option maxRecDepth 40000
namespace Oct.One.Darts

def case21 : Plan :=
  .fork (.far 0) [
    ([0],.leaf [(10000,0),(10000,0)] [.arm true 0 0 1,.tip 0 0]),
    ([1],.fork (.far 2) [
      ([0],.leaf [(0,10000),(10000,10000),(-10000,20000),(-10000,20000),(10000,20000)] [.arm false 4 6 5,.arm true 0 0 1,.arm true 0 1 5,.tip 0 1,.tip 2 0]),
      ([1],.leaf [(-10000,20000),(-10000,20000),(-20000,40000)] [.arm false 0 7 4,.arm true 0 1 5,.tip 2 1]),
      ([2],.leaf [(160000,0),(0,10000),(10000,0),(10000,0)] [.rad true,.arm true 0 0 1,.tip 0 1,.tip 2 2]),
      ([3],.leaf [(10000,0),(60000,70000),(80000,-40000),(140000,40000),(30000,90000)] [.arm false 5 5 1,.arm true 0 0 1,.arm true 5 13 0,.tip 0 1,.tip 2 3]),
      ([4],.leaf [(100000,10000),(10000,0),(100000,-40000),(30000,20000),(40000,60000)] [.arm false 0 3 4,.arm true 5 6 4,.arm true 5 12 4,.tip 0 1,.tip 2 4]),
      ([5],.leaf [(20000,10000),(-10000,10000),(10000,0),(-10000,10000),(30000,10000)] [.arm false 0 3 4,.arm true 0 1 5,.arm true 1 5 5,.tip 0 1,.tip 2 5]),
      ([6],.leaf [(90000,-10000),(130000,-80000),(110000,-30000),(140000,-40000),(70000,40000)] [.arm false 0 3 4,.arm false 5 5 1,.arm true 5 6 4,.tip 0 1,.tip 2 6]),
      ([7],.leaf [(30000,10000),(50000,-30000),(160000,-40000),(80000,20000),(180000,30000)] [.arm false 5 5 1,.arm true 0 0 1,.arm true 5 13 0,.tip 0 1,.tip 2 7])]),
    ([2],.leaf [(10000,0),(10000,0)] [.arm true 0 2 0,.tip 0 2]),
    ([3],.leaf [(960000,-160000),(10000,10000),(40000,20000),(50000,30000)] [.rad true,.arm false 5 5 1,.arm true 4 3 0,.tip 0 3]),
    ([4],.leaf [(10000,0),(10000,0)] [.arm false 0 2 0,.tip 0 4]),
    ([5],.fork (.far 2) [
      ([0],.leaf [(20000,10000),(30000,0),(20000,0),(10000,30000),(20000,30000)] [.arm false 0 7 4,.arm true 0 1 5,.arm true 0 9 5,.tip 0 5,.tip 2 0]),
      ([1],.leaf [(320000,-160000),(60000,20000),(30000,30000),(30000,10000),(60000,40000)] [.rad false,.arm false 0 14 4,.arm true 0 1 5,.tip 0 5,.tip 2 1]),
      ([2],.leaf [(0,160000),(10000,0),(10000,0),(0,10000)] [.rad true,.arm true 0 0 1,.tip 0 5,.tip 2 2]),
      ([3],.leaf [(50000,-30000),(40000,-20000),(40000,-20000),(40000,30000),(90000,0)] [.arm false 5 5 1,.arm true 0 0 1,.arm true 5 6 4,.tip 0 5,.tip 2 3]),
      ([4],.leaf [(30000,20000),(-20000,20000),(10000,10000),(20000,30000),(0,20000)] [.arm false 0 3 4,.arm false 0 15 0,.arm true 5 4 5,.tip 0 5,.tip 2 4]),
      ([5],.leaf [(0,20000),(10000,0),(20000,-10000),(-10000,30000)] [.arm false 0 3 4,.arm true 1 5 5,.tip 0 5,.tip 2 5]),
      ([6],.leaf [(0,140000),(20000,-10000),(40000,0),(70000,80000),(110000,0)] [.arm false 0 15 0,.arm true 5 6 4,.arm true 5 12 4,.tip 0 5,.tip 2 6]),
      ([7],.leaf [(90000,-60000),(80000,20000),(80000,-30000),(50000,80000),(-20000,90000)] [.arm false 5 5 1,.arm false 0 15 0,.arm true 5 6 4,.tip 0 5,.tip 2 7])]),
    ([6],.leaf [(10000,0),(10000,0)] [.arm false 1 0 0,.tip 0 6]),
    ([7],.leaf [(320000,0),(10000,0),(10000,0)] [.rad false,.arm false 5 1 0,.tip 0 7])]

theorem ok21 : verify 2 1 3 init case21 = true := by decide +kernel

end Oct.One.Darts
#print axioms Oct.One.Darts.ok21
