import OctDartsVerify

/-! Directional certificate, relative orientation 6, site 1. -/
set_option autoImplicit false
set_option maxHeartbeats 180000000
set_option maxRecDepth 40000
namespace Oct.One.Darts

def case61 : Plan :=
  .fork (.far 5) [
    ([0],.leaf [(10000,0),(10000,0)] [.arm true 5 0 1,.tip 5 0]),
    ([1],.fork (.far 4) [
      ([0],.leaf [(0,10000),(30000,-20000),(0,10000),(0,20000),(30000,-20000)] [.arm false 0 7 4,.arm true 5 0 1,.arm true 1 1 5,.tip 5 1,.tip 4 0]),
      ([1],.leaf [(10000,0),(10000,0),(-10000,20000),(30000,-20000)] [.arm false 0 7 4,.arm true 1 1 5,.tip 5 1,.tip 4 1]),
      ([2],.leaf [(640000,-160000),(10000,0),(30000,0),(0,20000),(0,20000)] [.rad false,.arm false 4 6 0,.arm true 5 0 1,.tip 5 1,.tip 4 2]),
      ([3],.leaf [(10000,0),(0,10000),(10000,0)] [.arm true 5 0 1,.tip 5 1,.tip 4 3]),
      ([4],.leaf [(-20000,90000),(-10000,10000),(20000,10000),(100000,0),(90000,10000)] [.arm false 0 3 5,.arm true 0 4 5,.arm true 0 5 5,.tip 5 1,.tip 4 4]),
      ([5],.leaf [(0,160000),(30000,30000),(20000,20000),(40000,40000),(10000,10000)] [.rad true,.arm false 0 7 4,.arm true 1 10 5,.tip 5 1,.tip 4 5]),
      ([6],.leaf [(-20000,40000),(-10000,20000),(0,10000),(80000,-10000),(10000,20000)] [.arm false 0 3 5,.arm true 5 0 1,.arm true 0 4 5,.tip 5 1,.tip 4 6]),
      ([7],.leaf [(40000,-10000),(40000,0),(10000,0),(0,60000),(10000,20000)] [.arm false 0 3 5,.arm true 5 0 1,.arm true 0 4 5,.tip 5 1,.tip 4 7])]),
    ([2],.leaf [(10000,20000),(10000,20000)] [.arm true 5 2 0,.tip 5 2]),
    ([3],.fork (.far 3) [
      ([0],.leaf [(160000,0),(0,10000),(10000,0),(10000,0)] [.rad true,.arm true 5 2 0,.tip 5 3,.tip 3 0]),
      ([1],.leaf [(-10000,20000),(20000,50000),(20000,0),(90000,20000),(0,50000)] [.arm false 5 5 0,.arm true 5 2 0,.arm true 0 4 5,.tip 5 3,.tip 3 1]),
      ([2],.leaf [(1280000,-320000),(0,10000),(10000,10000),(10000,20000)] [.rad false,.arm false 5 4 0,.arm true 5 2 0,.tip 3 2]),
      ([3],.leaf [(30000,10000),(40000,60000),(10000,50000),(60000,20000)] [.arm false 5 5 0,.arm true 5 3 0,.tip 5 3,.tip 3 3]),
      ([4],.leaf [(30000,10000),(-30000,50000),(40000,20000),(70000,30000),(70000,-10000)] [.arm false 5 5 0,.arm true 5 2 0,.arm true 0 6 4,.tip 5 3,.tip 3 4]),
      ([5],.leaf [(10000,50000),(120000,40000),(40000,60000),(190000,90000),(140000,-20000)] [.arm false 5 5 0,.arm true 5 2 0,.arm true 0 6 4,.tip 5 3,.tip 3 5]),
      ([6],.leaf [(30000,50000),(0,40000),(70000,-30000),(20000,50000),(20000,90000)] [.arm false 5 1 1,.arm true 0 6 4,.arm true 4 7 0,.tip 5 3,.tip 3 6]),
      ([7],.leaf [(10000,10000),(20000,-10000),(30000,10000),(30000,0),(30000,10000)] [.arm false 5 5 0,.arm true 5 3 0,.arm true 4 7 0,.tip 5 3,.tip 3 7])]),
    ([4],.leaf [(10000,20000),(10000,20000)] [.arm false 0 2 5,.tip 5 4]),
    ([5],.leaf [(-320000,640000),(0,20000),(10000,0),(10000,20000)] [.rad true,.arm false 0 3 5,.arm true 0 5 5,.tip 5 5]),
    ([6],.leaf [(10000,0),(10000,0)] [.arm false 1 0 5,.tip 5 6]),
    ([7],.leaf [(0,160000),(30000,20000),(30000,20000),(60000,40000)] [.rad true,.arm false 5 1 1,.arm true 4 7 0,.tip 5 7])]

theorem ok61 : verify 6 1 3 init case61 = true := by decide +kernel

end Oct.One.Darts
#print axioms Oct.One.Darts.ok61
