import Thin
namespace Disk
def c1_0 : Box := ⟨⟨0,⟨form 0 0 0 0,form 0 0 0 0⟩,form 28 4 0 0,⟨⟨0,0⟩,[0],[],[],0,0⟩,(.tip 0)⟩,⟨form 0 0 1 0,form 0 0 1 0⟩,⟨form (-3) 2 1 0,form 1 (-1) 1 0⟩⟩
def c1_1 : Box := ⟨⟨1,⟨form 0 0 0 0,form 0 0 0 0⟩,form 28 4 0 0,⟨⟨0,0⟩,[3],[],[],0,0⟩,(.tip 1)⟩,⟨form 0 0 1 0,form 0 0 1 0⟩,⟨form (-3) 2 1 0,form 1 (-1) 1 0⟩⟩
def c1_2 : Box := ⟨⟨2,⟨form 0 0 0 0,form 0 0 0 0⟩,form 28 4 0 0,⟨⟨0,0⟩,[6],[],[],0,0⟩,(.tip 2)⟩,⟨form 0 0 1 0,form 0 0 1 0⟩,⟨form (-3) 2 1 0,form 1 (-1) 1 0⟩⟩
def blk1_0 : List Box := [c1_0,c1_1]
def seg1_0 : Links := []
def blk1_1 : List Box := [c1_2]
def seg1_1 : Links := []
def table1 : List Box := (blk1_0++blk1_1)
def links1 : List (Box × Box) := (seg1_0++seg1_1)
end Disk
