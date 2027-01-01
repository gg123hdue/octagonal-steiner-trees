import OctDartsVerify

/-! Directional certificate, relative orientation 6, site 0. -/
set_option autoImplicit false
set_option maxHeartbeats 180000000
set_option maxRecDepth 40000
namespace Oct.One.Darts

def case60 : Plan :=
  .fork (.far 4) [
    ([0],.leaf [(-10000,10000),(20000,20000),(20000,-10000),(70000,-10000),(80000,20000)] [.arm false 5 5 0,.arm false 4 6 0,.arm false 0 7 4,.arm true 5 0 1,.tip 4 0]),
    ([1],.leaf [(0,10000),(0,10000)] [.arm false 0 7 4,.tip 4 1]),
    ([2],.leaf [(0,7360000),(10000,0),(10000,0)] [.rad true,.arm true 5 2 0,.tip 4 2]),
    ([3],.leaf [(-10000,20000),(-10000,20000)] [.arm true 5 3 0,.tip 4 3]),
    ([4],.fork (.far 5) [
      ([0],.leaf [(20000,30000),(130000,10000),(40000,20000),(40000,120000),(70000,-10000)] [.arm false 5 1 1,.arm false 0 3 5,.arm true 0 4 4,.tip 4 4,.tip 5 0]),
      ([1],.fork (.hit false 0) [
        ([0,1,2,3,4,5,6,7],.leaf [(10000,0),(20000,10000),(80000,70000),(30000,0),(40000,100000)] [.arm false 5 1 1,.arm true 0 6 4,.tip 4 4,.tip 5 1,.arm false 0 15 9]),
        ([8],.leaf [(-10000,10000),(0,10000),(-20000,40000),(50000,0),(160000,-60000)] [.arm false 5 1 1,.arm true 0 6 4,.tip 4 4,.tip 5 1,.arm false 0 14 5])]),
      ([2],.leaf [(20000,30000),(20000,30000),(50000,30000),(150000,30000),(100000,0)] [.arm false 0 3 5,.arm false 5 5 0,.arm true 0 4 4,.tip 4 4,.tip 5 2]),
      ([3],.leaf [(0,7360000),(30000,20000),(30000,20000),(80000,60000),(60000,40000)] [.rad false,.arm false 1 0 5,.arm true 0 6 4,.tip 4 4,.tip 5 3]),
      ([4],.leaf [(10000,20000),(10000,20000)] [.arm false 0 2 5,.tip 5 4]),
      ([5],.leaf [(-10000,20000),(-10000,20000)] [.arm false 0 3 5,.tip 5 5]),
      ([6],.leaf [(40000,-10000),(0,20000),(10000,0),(10000,20000),(40000,-10000)] [.arm false 1 0 5,.arm false 0 2 5,.arm true 0 4 4,.tip 4 4,.tip 5 6]),
      ([7],.leaf [(44160000,7360000),(30000,30000),(10000,10000),(40000,20000),(40000,20000)] [.rad false,.arm false 1 0 5,.arm true 0 6 4,.tip 4 4,.tip 5 7])]),
    ([5],.leaf [(-10000,20000),(-10000,20000)] [.arm false 0 3 5,.tip 4 5]),
    ([6],.leaf [(14720000,0),(20000,20000),(30000,20000),(50000,40000)] [.rad true,.arm false 1 0 5,.arm true 0 6 4,.tip 4 6]),
    ([7],.leaf [(0,10000),(0,10000)] [.arm true 4 7 0,.tip 4 7])]

theorem ok60 : verify 6 0 4 init case60 = true := by decide +kernel

end Oct.One.Darts
#print axioms Oct.One.Darts.ok60
