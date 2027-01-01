import OctFillLoopStep
namespace Oct.Fill.Loop
set_option maxHeartbeats 24000000
set_option maxRecDepth 20000

theorem stuck : spikes (pts band) (pts band) pairs = true := by decide +kernel

end Oct.Fill.Loop
#print axioms Oct.Fill.Loop.stuck
