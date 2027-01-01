import OctDartsVerify

/-! Directional certificate, relative orientation 7, site 1. -/
set_option autoImplicit false
set_option maxHeartbeats 180000000
set_option maxRecDepth 40000
namespace Oct.One.Darts

def case71 : Plan :=
  .fork (.far 5) [
    ([0],.leaf [(10000,20000),(10000,20000)] [.arm true 5 0 1,.tip 5 0]),
    ([1],.fork (.far 4) [
      ([0],.leaf [(0,10000),(40000,0),(-10000,20000),(-10000,20000),(40000,10000)] [.arm false 4 6 0,.arm true 5 0 1,.arm true 5 1 5,.tip 5 1,.tip 4 0]),
      ([1],.leaf [(10000,0),(10000,0),(20000,0)] [.arm false 0 7 0,.arm true 5 1 5,.tip 4 1]),
      ([2],.leaf [(0,10000),(10000,0),(10000,0)] [.arm true 5 0 1,.tip 5 1,.tip 4 2]),
      ([3],.leaf [(10000,10000),(130000,30000),(0,40000),(20000,110000),(140000,20000)] [.arm false 5 5 1,.arm true 5 0 1,.arm true 0 13 0,.tip 5 1,.tip 4 3]),
      ([4],.leaf [(40000,-10000),(10000,0),(-10000,20000),(0,20000)] [.arm false 0 3 4,.arm true 0 4 5,.tip 5 1,.tip 4 4]),
      ([5],.leaf [(0,10000),(10000,0),(10000,0),(0,10000)] [.arm false 0 3 4,.arm true 5 1 5,.tip 5 1,.tip 4 5]),
      ([6],.leaf [(110000,20000),(-40000,40000),(10000,60000),(20000,110000),(140000,60000)] [.arm false 0 3 4,.arm false 5 10 5,.arm true 0 6 4,.tip 5 1,.tip 4 6]),
      ([7],.leaf [(10000,10000),(-10000,10000),(0,40000),(0,40000),(20000,70000)] [.arm false 5 5 1,.arm true 5 0 1,.arm true 0 13 0,.tip 5 1,.tip 4 7])]),
    ([2],.leaf [(-10000,20000),(-10000,20000)] [.arm true 5 2 0,.tip 5 2]),
    ([3],.leaf [(0,320000),(10000,0),(-20000,20000),(-10000,20000)] [.rad false,.arm false 5 5 1,.arm true 4 3 0,.tip 5 3]),
    ([4],.leaf [(-10000,20000),(-10000,20000)] [.arm false 0 2 5,.tip 5 4]),
    ([5],.fork (.far 4) [
      ([0],.leaf [(10000,0),(20000,-10000),(20000,0),(-10000,20000),(0,20000)] [.arm false 0 7 0,.arm true 5 1 5,.arm true 5 9 5,.tip 5 5,.tip 4 0]),
      ([1],.leaf [(40000,10000),(10000,20000),(40000,10000),(10000,20000)] [.arm false 0 3 4,.arm true 5 1 5,.tip 5 5,.tip 4 1]),
      ([2],.leaf [(10000,0),(10000,0),(0,10000)] [.arm true 5 0 1,.tip 5 5,.tip 4 2]),
      ([3],.leaf [(10000,10000),(20000,20000),(0,40000),(110000,10000),(140000,20000)] [.arm false 5 5 1,.arm true 5 0 1,.arm true 0 13 0,.tip 5 5,.tip 4 3]),
      ([4],.leaf [(40000,-10000),(10000,0),(40000,-10000),(10000,0)] [.arm false 0 3 4,.arm true 0 4 5,.tip 5 5,.tip 4 4]),
      ([5],.leaf [(0,160000),(10000,0),(10000,0)] [.rad false,.arm false 0 3 4,.tip 4 5]),
      ([6],.leaf [(0,10000),(-10000,20000),(10000,0),(0,20000),(20000,0)] [.arm false 0 2 5,.arm false 0 3 4,.arm true 0 6 4,.tip 5 5,.tip 4 6]),
      ([7],.leaf [(-20000,40000),(-20000,40000),(0,30000),(90000,-10000),(30000,60000)] [.arm false 0 2 5,.arm false 5 10 5,.arm true 0 6 4,.tip 5 5,.tip 4 7])]),
    ([6],.leaf [(10000,20000),(10000,20000)] [.arm false 1 0 5,.tip 5 6]),
    ([7],.leaf [(640000,0),(10000,0),(10000,0),(20000,0)] [.rad true,.arm false 5 1 5,.arm true 0 7 0,.tip 5 7])]

theorem ok71 : verify 7 1 3 init case71 = true := by decide +kernel

end Oct.One.Darts
#print axioms Oct.One.Darts.ok71
