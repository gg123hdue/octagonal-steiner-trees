import Thin
namespace Disk
def c2_0 : Box := ⟨⟨0,⟨form 0 0 0 0,form 0 0 0 0⟩,form 28 4 0 0,⟨⟨0,0⟩,[0],[],[],0,0⟩,(.tip 0)⟩,⟨form 0 0 1 0,form 0 0 1 0⟩,⟨form (-3) 2 1 0,form 1 (-1) 1 0⟩⟩
def c2_1 : Box := ⟨⟨1,⟨form 0 0 0 0,form 0 0 0 0⟩,form 28 4 0 0,⟨⟨0,0⟩,[3],[],[],0,0⟩,(.tip 1)⟩,⟨form 0 0 1 0,form 0 0 1 0⟩,⟨form (-3) 2 1 0,form 1 (-1) 1 0⟩⟩
def c2_2 : Box := ⟨⟨2,⟨form 0 0 0 0,form 0 0 0 0⟩,form 28 4 0 0,⟨⟨0,0⟩,[6],[],[],0,0⟩,(.tip 2)⟩,⟨form 0 0 1 0,form 0 0 1 0⟩,⟨form (-3) 2 1 0,form 1 (-1) 1 0⟩⟩
def c2_3 : Box := ⟨⟨1,⟨form 0 0 0 0,form 20 0 (-10) 10⟩,form (-24) 28 40 (-30),⟨⟨-1,1⟩,[2,4],[2],[2],1,1⟩,(.merge 2 (.tip 2) (.tip 0))⟩,⟨form 0 0 1 0,form 0 0 1 0⟩,⟨form (-3) 2 1 0,form 1 (-1) 1 0⟩⟩
def c2_4 : Box := ⟨⟨2,⟨form (-40) 20 20 (-20),form 0 0 0 0⟩,form 16 8 0 0,⟨⟨0,-1⟩,[4,7],[4],[1],2,1⟩,(.merge 4 (.tip 0) (.tip 1))⟩,⟨form 0 0 1 0,form 0 0 1 0⟩,⟨form (-3) 2 1 0,form 1 (-1) 1 0⟩⟩
def c2_5 : Box := ⟨⟨1,⟨form 40 (-20) (-20) 20,form 20 0 (-10) 10⟩,form 4 12 20 (-10),⟨⟨-1,1⟩,[0,3,4],[1,3],[1,3],3,1⟩,(.merge 3 (.merge 4 (.tip 0) (.tip 1)) (.tip 0))⟩,⟨form 0 0 1 0,form 0 0 1 0⟩,⟨form (-3) 2 1 0,form 1 (-1) 1 0⟩⟩
def c2_6 : Box := ⟨⟨0,⟨form 0 0 (-10) 10,form (-60) 20 40 (-40)⟩,form 92 (-44) (-50) 40,⟨⟨1,0⟩,[4,7,0,2],[4,0,1],[1,3,2],4,2⟩,(.merge 1 (.merge 3 (.merge 4 (.tip 0) (.tip 1)) (.tip 0)) (.tip 2))⟩,⟨form 0 0 1 0,form 0 0 1 0⟩,⟨form (-3) 2 1 0,form 1 (-1) 1 0⟩⟩
def c2_7 : Box := ⟨⟨2,⟨form (-80) 40 50 (-60),form 60 (-20) (-40) 40⟩,form (-52) 44 70 (-40),⟨⟨0,-2⟩,[0,3,4,6,6,0],[1,3,4,4,5],[1,3,2,4,2],6,2⟩,(.merge 4 (.merge 1 (.merge 3 (.merge 4 (.tip 0) (.tip 1)) (.tip 0)) (.tip 2)) (.merge 2 (.tip 2) (.tip 0)))⟩,⟨form 0 0 1 0,form 0 0 1 0⟩,⟨form (-3) 2 1 0,form 1 (-1) 1 0⟩⟩
def c2_8 : Box := ⟨⟨1,⟨form 80 (-40) (-50) 60,form 0 (-20) 10 10⟩,form 0 20 40 (-20),⟨⟨0,1⟩,[4,7,0,2,2,4,0,3,4,6],[4,0,1,1,2,5,1,3,4],[1,3,2,4,2,8,1,3,2],7,3⟩,(.merge 5 (.merge 4 (.merge 1 (.merge 3 (.merge 4 (.tip 0) (.tip 1)) (.tip 0)) (.tip 2)) (.merge 2 (.tip 2) (.tip 0))) (.merge 1 (.merge 3 (.merge 4 (.tip 0) (.tip 1)) (.tip 0)) (.tip 2)))⟩,⟨form 0 0 1 0,form 0 0 1 0⟩,⟨form (-3) 2 1 0,form 1 (-1) 1 0⟩⟩
def blk2_0 : List Box := [c2_0,c2_1]
def seg2_0 : Links := [(c2_0,c2_1)]
def blk2_1 : List Box := [c2_2,c2_3]
def seg2_1 : Links := [(c2_2,c2_0)]
def blk2_2 : List Box := [c2_4,c2_5]
def seg2_2 : Links := [(c2_4,c2_0),(c2_5,c2_2)]
def blk2_3 : List Box := [c2_6,c2_7]
def seg2_3 : Links := [(c2_6,c2_3),(c2_7,c2_6)]
def blk2_4 : List Box := [c2_8]
def seg2_4 : Links := []
def table2 : List Box := ((blk2_0++blk2_1)++(blk2_2++(blk2_3++blk2_4)))
def links2 : List (Box × Box) := ((seg2_0++seg2_1)++(seg2_2++(seg2_3++seg2_4)))
end Disk
