import OctDartsVerify

/-! Directional certificate, relative orientation 7, site 2. -/
set_option autoImplicit false
set_option maxHeartbeats 180000000
set_option maxRecDepth 40000
namespace Oct.One.Darts

def case72 : Plan :=
  .fork (.far 2) [
    ([0],.fork (.far 0) [
      ([0],.leaf [(20000,0),(20000,-10000),(30000,-10000),(10000,0)] [.arm false 4 6 0,.arm true 5 0 1,.tip 2 0,.tip 0 0]),
      ([1],.leaf [(50000,-20000),(40000,0),(10000,0),(20000,0),(80000,-20000)] [.arm false 0 7 0,.arm false 0 13 0,.arm true 5 1 5,.tip 2 0,.tip 0 1]),
      ([2],.leaf [(320000,1600000),(30000,10000),(30000,10000),(60000,20000)] [.rad true,.arm false 5 4 0,.arm true 5 2 0,.tip 0 2]),
      ([3],.leaf [(-320000,640000),(30000,10000),(30000,10000),(20000,30000),(20000,30000)] [.rad true,.arm false 5 4 0,.arm true 5 2 0,.tip 2 0,.tip 0 3]),
      ([4],.leaf [(140000,-60000),(90000,-40000),(-20000,20000),(110000,0),(0,50000)] [.arm false 0 14 0,.arm true 5 0 1,.arm true 5 9 5,.tip 2 0,.tip 0 4]),
      ([5],.leaf [(110000,20000),(10000,0),(0,40000),(40000,80000),(40000,60000)] [.arm false 0 7 0,.arm true 5 1 5,.arm true 5 9 5,.tip 2 0,.tip 0 5]),
      ([6],.leaf [(0,10000),(-40000,40000),(-20000,40000),(-10000,70000),(-10000,40000)] [.arm false 5 5 1,.arm false 0 14 0,.arm true 5 0 1,.tip 2 0,.tip 0 6]),
      ([7],.leaf [(-10000,30000),(10000,10000),(20000,10000),(20000,60000),(80000,0)] [.arm false 5 5 1,.arm true 5 0 1,.arm true 5 2 0,.tip 2 0,.tip 0 7])]),
    ([1],.leaf [(30000,0),(10000,0),(40000,0)] [.arm false 0 7 0,.arm true 5 1 5,.tip 2 1]),
    ([2],.leaf [(10000,50000),(10000,50000),(20000,100000)] [.arm false 5 4 0,.arm true 5 2 0,.tip 2 2]),
    ([3],.fork (.far 1) [
      ([0],.leaf [(-320000,640000),(30000,10000),(30000,10000),(20000,30000),(20000,30000)] [.rad true,.arm false 5 4 0,.arm true 5 2 0,.tip 2 3,.tip 1 0]),
      ([1],.leaf [(-10000,10000),(20000,0),(30000,0),(60000,0),(0,40000)] [.arm false 5 4 0,.arm false 5 11 1,.arm true 5 0 1,.tip 2 3,.tip 1 1]),
      ([2],.leaf [(320000,1600000),(30000,10000),(30000,10000),(60000,20000)] [.rad true,.arm false 5 4 0,.arm true 5 2 0,.tip 1 2]),
      ([3],.leaf [(-20000,20000),(0,10000),(-10000,20000),(-10000,10000)] [.arm false 5 5 1,.arm true 4 3 0,.tip 2 3,.tip 1 3]),
      ([4],.leaf [(110000,-70000),(40000,-20000),(40000,20000),(110000,-20000),(80000,-10000)] [.arm false 5 5 1,.arm true 5 0 1,.arm true 0 13 0,.tip 2 3,.tip 1 4]),
      ([5],.leaf [(30000,-10000),(10000,10000),(0,20000),(30000,30000),(-10000,40000)] [.arm false 5 5 1,.arm true 5 0 1,.arm true 0 13 0,.tip 2 3,.tip 1 5]),
      ([6],.leaf [(-60000,60000),(50000,20000),(120000,-80000),(-20000,70000),(70000,0)] [.arm false 5 10 5,.arm true 0 7 0,.arm true 0 13 0,.tip 2 3,.tip 1 6]),
      ([7],.leaf [(10000,10000),(0,20000),(30000,-10000),(0,20000),(40000,0)] [.arm false 5 1 5,.arm true 4 3 0,.arm true 0 7 0,.tip 2 3,.tip 1 7])]),
    ([4],.leaf [(10000,50000),(10000,50000),(20000,100000)] [.arm false 0 2 5,.arm true 0 4 5,.tip 2 4]),
    ([5],.leaf [(0,160000),(0,10000),(-10000,10000),(-10000,20000)] [.rad false,.arm false 0 3 4,.arm true 1 5 5,.tip 2 5]),
    ([6],.leaf [(0,160000),(-10000,10000),(0,10000),(-10000,20000)] [.rad true,.arm false 1 0 5,.arm true 0 6 4,.tip 2 6]),
    ([7],.leaf [(10000,0),(30000,0),(40000,0)] [.arm false 5 1 5,.arm true 0 7 0,.tip 2 7])]

theorem ok72 : verify 7 2 3 init case72 = true := by decide +kernel

end Oct.One.Darts
#print axioms Oct.One.Darts.ok72
