import OctDartsVerify

/-! Directional certificate, relative orientation 3, site 0. -/
set_option autoImplicit false
set_option maxHeartbeats 180000000
set_option maxRecDepth 40000
namespace Oct.One.Darts

def case30 : Plan :=
  .fork (.far 4) [
    ([0],.fork (.hit true 0) [
      ([0,1,2,4,5,6,7,8],.leaf [(63680000,0),(30000,20000),(60000,40000),(30000,20000)] [.rad false,.arm false 4 6 5,.tip 4 0,.arm true 0 0 3]),
      ([3],.leaf [(50000,20000),(40000,-20000),(0,50000),(70000,70000),(40000,-20000)] [.arm false 4 6 5,.arm false 4 12 5,.arm true 0 0 1,.tip 4 0,.arm true 0 9 1])]),
    ([1],.fork (.far 5) [
      ([0],.leaf [(10000,10000),(0,40000),(20000,0),(0,40000),(30000,10000)] [.arm false 4 6 5,.arm false 0 7 5,.arm true 0 0 1,.tip 4 1,.tip 5 0]),
      ([1],.leaf [(10000,20000),(10000,20000)] [.arm false 0 7 5,.tip 5 1]),
      ([2],.leaf [(-63680000,159200000),(20000,10000),(0,20000),(30000,10000),(30000,10000)] [.rad true,.arm false 4 6 5,.arm true 0 0 1,.tip 4 1,.tip 5 2]),
      ([3],.leaf [(20000,0),(50000,-30000),(60000,20000),(10000,90000),(100000,30000)] [.arm false 4 4 1,.arm true 0 0 1,.arm true 0 8 1,.tip 4 1,.tip 5 3]),
      ([4],.fork (.hit false 4) [
        ([0,1,2,4,5,6,7,8],.fork (.hit true 0) [
          ([0,1,2,3,4,5,6,7],.fork (.hit false 0) [
            ([0,1,2,3,4,5,6,7],.leaf [(30000,160000),(160000,-70000),(30000,0),(-20000,40000),(-280000,380000)] [.tip 4 1,.tip 5 4,.arm false 4 4 3,.arm true 0 1 9,.arm false 0 14 9]),
            ([8],.leaf [(170000,-30000),(20000,120000),(30000,0),(-20000,40000),(-280000,380000)] [.tip 4 1,.tip 5 4,.arm false 4 4 3,.arm true 0 1 9,.arm false 0 15 5])]),
          ([8],.leaf [(160000,20000),(50000,90000),(0,60000),(30000,20000),(-20000,20000)] [.arm false 0 3 4,.tip 4 1,.tip 5 4,.arm true 0 0 5,.arm true 0 8 5])]),
        ([3],.leaf [(-10000,50000),(60000,10000),(40000,-10000),(10000,0),(0,20000)] [.arm false 0 3 4,.tip 4 1,.tip 5 4,.arm false 4 6 1,.arm false 4 13 1])]),
      ([5],.leaf [(-10000,20000),(-10000,20000)] [.arm false 0 3 4,.tip 5 5]),
      ([6],.leaf [(100000,20000),(30000,0),(20000,40000),(50000,90000),(60000,0)] [.arm false 0 3 4,.arm false 5 5 1,.arm true 0 9 5,.tip 4 1,.tip 5 6]),
      ([7],.leaf [(-30000,30000),(60000,-20000),(0,40000),(130000,-40000),(160000,-40000)] [.arm false 5 5 1,.arm true 0 9 5,.arm true 5 13 0,.tip 4 1,.tip 5 7])]),
    ([2],.leaf [(0,10000),(0,10000)] [.arm true 4 2 0,.tip 4 2]),
    ([3],.leaf [(-10000,20000),(-10000,20000)] [.arm true 4 3 0,.tip 4 3]),
    ([4],.leaf [(0,10000),(0,10000)] [.arm false 0 2 4,.tip 4 4]),
    ([5],.leaf [(-10000,20000),(-10000,20000)] [.arm false 0 3 4,.tip 4 5]),
    ([6],.leaf [(0,31840000),(30000,20000),(30000,20000),(60000,40000)] [.rad false,.arm false 1 0 0,.arm true 5 6 4,.tip 4 6]),
    ([7],.leaf [(0,31840000),(10000,0),(10000,0)] [.rad true,.arm true 5 7 0,.tip 4 7])]

theorem ok30 : verify 3 0 6 init case30 = true := by decide +kernel

end Oct.One.Darts
#print axioms Oct.One.Darts.ok30
