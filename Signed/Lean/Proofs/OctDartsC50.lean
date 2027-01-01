import OctDartsVerify

/-! Directional certificate, relative orientation 5, site 0. -/
set_option autoImplicit false
set_option maxHeartbeats 180000000
set_option maxRecDepth 40000
namespace Oct.One.Darts

def case50 : Plan :=
  .fork (.far 5) [
    ([0],.fork (.far 4) [
      ([0],.leaf [(10000,10000),(20000,0),(-20000,40000),(50000,-30000)] [.arm false 4 6 4,.arm true 1 0 1,.tip 5 0,.tip 4 0]),
      ([1],.leaf [(-10000,20000),(-10000,20000)] [.arm false 0 7 4,.tip 4 1]),
      ([2],.leaf [(960000,0),(30000,20000),(80000,50000),(80000,50000),(30000,20000)] [.rad true,.arm false 4 4 0,.arm true 1 0 1,.tip 5 0,.tip 4 2]),
      ([3],.leaf [(-320000,640000),(10000,0),(30000,0),(0,20000),(0,20000)] [.rad false,.arm false 4 4 0,.arm true 5 2 0,.tip 5 0,.tip 4 3]),
      ([4],.leaf [(-50000,50000),(0,60000),(40000,40000),(160000,20000),(-30000,40000)] [.arm false 0 7 4,.arm false 4 12 0,.arm true 1 9 5,.tip 5 0,.tip 4 4]),
      ([5],.fork (.hit false 4) [
        ([0,1,2,3,4,5,7,8],.leaf [(-40000,40000),(40000,0),(90000,20000),(40000,-10000),(30000,30000)] [.arm false 0 7 4,.arm true 1 9 5,.tip 5 0,.tip 4 5,.arm false 4 6 2]),
        ([6],.leaf [(-30000,70000),(80000,-20000),(100000,10000),(60000,-10000),(30000,0)] [.arm false 0 7 4,.arm true 1 9 5,.tip 5 0,.tip 4 5,.arm false 4 4 4])]),
      ([6],.leaf [(60000,0),(-10000,10000),(40000,20000),(40000,70000),(-30000,40000)] [.arm false 4 12 0,.arm true 5 2 0,.arm true 1 9 5,.tip 5 0,.tip 4 6]),
      ([7],.leaf [(50000,10000),(50000,10000),(20000,50000)] [.arm true 5 3 0,.tip 5 0,.tip 4 7])]),
    ([1],.leaf [(-10000,20000),(-10000,20000)] [.arm false 0 7 4,.tip 5 1]),
    ([2],.leaf [(10000,0),(10000,0)] [.arm true 5 2 0,.tip 5 2]),
    ([3],.leaf [(10000,20000),(10000,20000)] [.arm true 5 3 0,.tip 5 3]),
    ([4],.leaf [(10000,0),(10000,0)] [.arm false 0 2 5,.tip 5 4]),
    ([5],.leaf [(10000,20000),(10000,20000)] [.arm false 0 3 5,.tip 5 5]),
    ([6],.leaf [(640000,-160000),(20000,20000),(30000,20000),(50000,40000)] [.rad true,.arm false 1 0 1,.arm true 4 6 4,.tip 5 6]),
    ([7],.leaf [(-10000,20000),(-10000,20000)] [.arm true 4 7 0,.tip 5 7])]

theorem ok50 : verify 5 0 4 init case50 = true := by decide +kernel

end Oct.One.Darts
#print axioms Oct.One.Darts.ok50
