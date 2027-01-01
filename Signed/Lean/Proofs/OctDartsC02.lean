import OctDartsVerify

/-! Directional certificate, relative orientation 0, site 2. -/
set_option autoImplicit false
set_option maxHeartbeats 180000000
set_option maxRecDepth 40000
namespace Oct.One.Darts

def case02 : Plan :=
  .fork (.far 2) [
    ([0],.leaf [(0,10000),(-10000,10000),(-10000,20000)] [.arm false 4 6 4,.arm true 1 0 1,.tip 2 0]),
    ([1],.leaf [(30000,0),(10000,0),(40000,0)] [.arm false 0 7 0,.arm true 5 1 5,.tip 2 1]),
    ([2],.leaf [(10000,50000),(10000,50000),(20000,100000)] [.arm false 5 4 4,.arm true 0 2 0,.tip 2 2]),
    ([3],.leaf [(0,10000),(10000,10000),(10000,20000)] [.arm false 5 5 5,.arm true 0 3 0,.tip 2 3]),
    ([4],.leaf [(10000,50000),(10000,50000),(20000,100000)] [.arm false 0 2 0,.arm true 4 4 5,.tip 2 4]),
    ([5],.leaf [(10000,10000),(0,10000),(10000,20000)] [.arm false 0 3 0,.arm true 5 5 5,.tip 2 5]),
    ([6],.leaf [(-10000,10000),(0,10000),(-10000,20000)] [.arm false 1 0 1,.arm true 4 6 4,.tip 2 6]),
    ([7],.leaf [(10000,0),(30000,0),(40000,0)] [.arm false 5 1 5,.arm true 0 7 0,.tip 2 7])]

theorem ok02 : verify 0 2 2 init case02 = true := by decide +kernel

end Oct.One.Darts
#print axioms Oct.One.Darts.ok02
