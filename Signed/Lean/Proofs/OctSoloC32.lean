import OctSoloVerify

/-! Exact one-block certificate, relative orientation 3, site 2. -/
set_option autoImplicit false
set_option maxHeartbeats 180000000
set_option maxRecDepth 40000
namespace Oct.One

def case32 : Plan :=
  .fork (.far 3) [
    ([0],.leaf [(9,3),(-2,2),(5,-1),(-2,2),(14,3)] [.arm false 4 6 5,.arm false 4 12 5,.arm true 0 0 1,.arm true 0 9 5,.tip 3 0]),
    ([1],.fork (.far 5) [
      ([0],.leaf [(2,0),(4,0),(1,0),(2,0),(5,0)] [.arm false 4 6 5,.arm false 0 13 5,.arm true 0 0 1,.tip 3 1,.tip 5 0]),
      ([1],.leaf [(0,3),(0,1),(1,2),(-1,2)] [.arm false 0 7 5,.arm true 0 1 5,.tip 3 1,.tip 5 1]),
      ([2],.leaf [(3,2),(-4,6),(3,1),(6,2),(4,5)] [.arm false 4 6 5,.arm false 4 12 5,.arm true 0 0 1,.tip 3 1,.tip 5 2]),
      ([3],.leaf [(5,-1),(0,4),(0,10),(10,7),(9,6)] [.arm false 5 5 1,.arm false 5 11 1,.arm true 0 9 5,.tip 3 1,.tip 5 3]),
      ([4],.leaf [(7,1),(2,-1),(3,1),(4,4),(2,5)] [.arm false 0 3 4,.arm true 0 1 5,.arm true 1 5 5,.tip 3 1,.tip 5 4]),
      ([5],.leaf [(128,-32),(1,1),(0,1),(1,2)] [.rad true,.arm false 0 3 4,.arm true 1 5 5,.tip 5 5]),
      ([6],.leaf [(-1,3),(0,1),(4,-2),(8,-1),(-3,4)] [.arm false 0 3 4,.arm true 0 1 5,.arm true 0 9 5,.tip 3 1,.tip 5 6]),
      ([7],.leaf [(3,3),(-1,2),(8,2),(8,10),(2,5)] [.arm false 0 3 4,.arm false 5 5 1,.arm true 0 9 5,.tip 3 1,.tip 5 7])]),
    ([2],.leaf [(64,-16),(-1,2),(-1,2),(-2,4)] [.rad true,.arm false 5 4 1,.arm true 4 2 0,.tip 3 2]),
    ([3],.leaf [(-16,32),(0,1),(1,1),(1,2)] [.rad true,.arm false 5 5 1,.arm true 4 3 0,.tip 3 3]),
    ([4],.fork (.far 4) [
      ([0],.leaf [(7,-1),(0,4),(-4,4),(0,7),(9,1)] [.arm false 0 3 4,.arm true 0 9 5,.arm true 5 13 0,.tip 3 4,.tip 4 0]),
      ([1],.leaf [(9,2),(2,-1),(5,1),(3,7),(5,6)] [.arm false 0 3 4,.arm true 0 1 5,.arm true 1 5 5,.tip 3 4,.tip 4 1]),
      ([2],.leaf [(6,0),(8,-2),(-4,10),(15,1),(9,1)] [.arm false 0 3 4,.arm true 0 9 5,.arm true 5 13 0,.tip 3 4,.tip 4 2]),
      ([3],.leaf [(-7,7),(-4,4),(24,-8),(2,8),(9,1)] [.arm false 0 3 4,.arm true 0 9 5,.arm true 5 13 0,.tip 3 4,.tip 4 3]),
      ([4],.leaf [(2,3),(2,3),(1,5),(3,1)] [.arm false 0 2 4,.arm true 1 4 5,.tip 3 4,.tip 4 4]),
      ([5],.leaf [(0,96),(1,3),(4,0),(2,0),(3,3)] [.rad true,.arm false 0 3 4,.arm true 1 11 5,.tip 3 4,.tip 4 5]),
      ([6],.leaf [(0,4),(0,3),(3,1),(0,7),(3,1)] [.arm false 0 2 4,.arm true 1 4 5,.arm true 5 6 4,.tip 3 4,.tip 4 6]),
      ([7],.leaf [(-4,6),(10,3),(4,-2),(3,8),(7,4)] [.arm false 1 8 0,.arm true 5 6 4,.arm true 5 13 0,.tip 3 4,.tip 4 7])]),
    ([5],.fork (.far 4) [
      ([0],.leaf [(2,5),(3,2),(6,-4),(2,8),(3,1)] [.arm false 0 3 4,.arm true 0 1 5,.arm true 0 9 5,.tip 3 5,.tip 4 0]),
      ([1],.leaf [(-16,80),(3,3),(2,2),(3,3),(2,2)] [.rad true,.arm false 0 3 4,.arm true 0 1 5,.tip 3 5,.tip 4 1]),
      ([2],.leaf [(10,-1),(-4,9),(-2,3),(15,1),(5,2)] [.arm false 0 3 4,.arm true 0 9 5,.arm true 5 13 0,.tip 3 5,.tip 4 2]),
      ([3],.leaf [(-3,6),(8,-2),(8,-2),(2,8),(5,2)] [.arm false 0 3 4,.arm true 0 9 5,.arm true 5 13 0,.tip 3 5,.tip 4 3]),
      ([4],.leaf [(-3,6),(5,-3),(-2,4),(-4,8),(4,-1)] [.arm false 0 3 4,.arm true 1 4 5,.arm true 1 11 5,.tip 3 5,.tip 4 4]),
      ([5],.leaf [(3,1),(4,-1),(8,-2),(-1,2)] [.arm false 0 3 4,.arm true 1 5 5,.tip 3 5,.tip 4 5]),
      ([6],.leaf [(-1,9),(-1,9),(18,-1),(18,-1)] [.arm false 0 2 4,.arm true 1 4 5,.tip 3 5,.tip 4 6]),
      ([7],.leaf [(10,-5),(1,4),(4,3),(3,8),(13,7)] [.arm false 1 8 0,.arm true 5 6 4,.arm true 5 13 0,.tip 3 5,.tip 4 7])]),
    ([6],.leaf [(0,16),(3,2),(9,6),(12,8)] [.rad false,.arm false 1 0 0,.arm true 5 6 4,.tip 3 6]),
    ([7],.leaf [(-16,32),(0,1),(1,1),(1,2)] [.rad false,.arm false 5 1 0,.arm true 5 7 0,.tip 3 7])]

theorem ok32 : verify 3 2 6 init case32 = true := by decide +kernel

end Oct.One
#print axioms Oct.One.ok32
