import Thin
namespace Disk
def c3_0 : Box := ⟨⟨0,⟨form 0 0 0 0,form 0 0 0 0⟩,form 28 4 0 0,⟨⟨0,0⟩,[0],[],[],0,0⟩,(.tip 0)⟩,⟨form 0 0 1 0,form 0 0 1 0⟩,⟨form (-3) 2 1 0,form 1 (-1) 1 0⟩⟩
def c3_1 : Box := ⟨⟨1,⟨form 0 0 0 0,form 0 0 0 0⟩,form 28 4 0 0,⟨⟨0,0⟩,[3],[],[],0,0⟩,(.tip 1)⟩,⟨form 0 0 1 0,form 0 0 1 0⟩,⟨form (-3) 2 1 0,form 1 (-1) 1 0⟩⟩
def c3_2 : Box := ⟨⟨2,⟨form 0 0 0 0,form 0 0 0 0⟩,form 28 4 0 0,⟨⟨0,0⟩,[6],[],[],0,0⟩,(.tip 2)⟩,⟨form 0 0 1 0,form 0 0 1 0⟩,⟨form (-3) 2 1 0,form 1 (-1) 1 0⟩⟩
def c3_3 : Box := ⟨⟨0,⟨form (-20) 20 20 (-10),form 20 (-20) (-20) 10⟩,form 16 8 0 0,⟨⟨0,1⟩,[7,2],[1],[1],1,2⟩,(.merge 1 (.tip 1) (.tip 2))⟩,⟨form 0 0 1 0,form 0 0 1 0⟩,⟨form (-3) 2 1 0,form 1 (-1) 1 0⟩⟩
def c3_4 : Box := ⟨⟨1,⟨form 0 0 0 0,form 0 20 30 (-20)⟩,form 56 (-32) (-40) 30,⟨⟨-1,0⟩,[2,4],[3],[2],1,1⟩,(.merge 3 (.tip 2) (.tip 0))⟩,⟨form 0 0 1 0,form 0 0 1 0⟩,⟨form (-3) 2 1 0,form 1 (-1) 1 0⟩⟩
def c3_5 : Box := ⟨⟨2,⟨form 0 (-20) (-20) 10,form 0 0 0 0⟩,form 16 8 0 0,⟨⟨1,-1⟩,[4,7],[5],[1],2,1⟩,(.merge 5 (.tip 0) (.tip 1))⟩,⟨form 0 0 1 0,form 0 0 1 0⟩,⟨form (-3) 2 1 0,form 1 (-1) 1 0⟩⟩
def blk3_0 : List Box := [c3_0,c3_1]
def seg3_0 : Links := [(c3_0,c3_1),(c3_1,c3_2)]
def blk3_1 : List Box := [c3_2,c3_3]
def seg3_1 : Links := [(c3_2,c3_0)]
def blk3_2 : List Box := [c3_4,c3_5]
def seg3_2 : Links := []
def table3 : List Box := (blk3_0++(blk3_1++blk3_2))
def links3 : List (Box × Box) := (seg3_0++(seg3_1++seg3_2))
end Disk
