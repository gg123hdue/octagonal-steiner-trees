import Thin
namespace Disk
def c0_0 : Box := ⟨⟨0,⟨form 0 0 0 0,form 0 0 0 0⟩,form 28 4 0 0,⟨⟨0,0⟩,[0],[],[],0,0⟩,(.tip 0)⟩,⟨form 0 0 1 0,form 0 0 1 0⟩,⟨form (-3) 2 1 0,form 1 (-1) 1 0⟩⟩
def c0_1 : Box := ⟨⟨1,⟨form 0 0 0 0,form 0 0 0 0⟩,form 28 4 0 0,⟨⟨0,0⟩,[3],[],[],0,0⟩,(.tip 1)⟩,⟨form 0 0 1 0,form 0 0 1 0⟩,⟨form (-3) 2 1 0,form 1 (-1) 1 0⟩⟩
def c0_2 : Box := ⟨⟨2,⟨form 0 0 0 0,form 0 0 0 0⟩,form 28 4 0 0,⟨⟨0,0⟩,[6],[],[],0,0⟩,(.tip 2)⟩,⟨form 0 0 1 0,form 0 0 1 0⟩,⟨form (-3) 2 1 0,form 1 (-1) 1 0⟩⟩
def c0_3 : Box := ⟨⟨0,⟨form 20 0 (-10) 10,form (-20) 0 10 (-10)⟩,form 16 8 0 0,⟨⟨1,-1⟩,[7,2],[5],[1],1,2⟩,(.merge 5 (.tip 1) (.tip 2))⟩,⟨form 0 0 1 0,form 0 0 1 0⟩,⟨form (-3) 2 1 0,form 1 (-1) 1 0⟩⟩
def c0_4 : Box := ⟨⟨1,⟨form 0 0 0 0,form 60 (-20) (-40) 30⟩,form (-24) 28 60 (-40),⟨⟨0,1⟩,[2,4],[1],[2],1,1⟩,(.merge 1 (.tip 2) (.tip 0))⟩,⟨form 0 0 1 0,form 0 0 1 0⟩,⟨form (-3) 2 1 0,form 1 (-1) 1 0⟩⟩
def c0_5 : Box := ⟨⟨1,⟨form 0 0 0 0,form 20 0 (-20) 20⟩,form 4 12 40 (-30),⟨⟨0,1⟩,[2,3,6],[0,2],[3,1],1,3⟩,(.merge 0 (.tip 2) (.merge 5 (.tip 1) (.tip 2)))⟩,⟨form 0 0 1 0,form 0 0 1 0⟩,⟨form (-3) 2 1 0,form 1 (-1) 1 0⟩⟩
def c0_6 : Box := ⟨⟨2,⟨form 20 (-20) 0 (-10),form 0 0 0 0⟩,form 92 (-44) 40 (-30),⟨⟨-1,0⟩,[4,6,7,2],[2,3,5],[2,3,1],2,4⟩,(.merge 2 (.tip 0) (.merge 0 (.tip 2) (.merge 5 (.tip 1) (.tip 2))))⟩,⟨form 0 0 1 0,form 0 0 1 0⟩,⟨form (-3) 2 1 0,form 1 (-1) 1 0⟩⟩
def c0_7 : Box := ⟨⟨0,⟨form (-20) 20 10 10,form (-40) 0 30 (-40)⟩,form (-52) 44 120 (-90),⟨⟨2,-2⟩,[6,0,0,2,3,6],[4,5,5,0,2],[2,4,2,3,1],2,6⟩,(.merge 5 (.merge 1 (.tip 2) (.tip 0)) (.merge 2 (.tip 0) (.merge 0 (.tip 2) (.merge 5 (.tip 1) (.tip 2)))))⟩,⟨form 0 0 1 0,form 0 0 1 0⟩,⟨form (-3) 2 1 0,form 1 (-1) 1 0⟩⟩
def c0_8 : Box := ⟨⟨1,⟨form (-20) 20 0 10,form (-20) 20 0 20⟩,form 0 20 180 (-130),⟨⟨-1,1⟩,[0,2,3,6,2,4,4,6,7,2],[5,0,2,4,1,2,2,3,5],[2,3,1,8,2,4,2,3,1],3,7⟩,(.merge 4 (.merge 2 (.tip 0) (.merge 0 (.tip 2) (.merge 5 (.tip 1) (.tip 2)))) (.merge 5 (.merge 1 (.tip 2) (.tip 0)) (.merge 2 (.tip 0) (.merge 0 (.tip 2) (.merge 5 (.tip 1) (.tip 2))))))⟩,⟨form 0 0 1 0,form 0 0 1 0⟩,⟨form (-3) 2 1 0,form 1 (-1) 1 0⟩⟩
def blk0_0 : List Box := [c0_0,c0_1]
def seg0_0 : Links := [(c0_0,c0_5),(c0_1,c0_2)]
def blk0_1 : List Box := [c0_2,c0_3]
def seg0_1 : Links := [(c0_2,c0_0),(c0_2,c0_3)]
def blk0_2 : List Box := [c0_4,c0_5]
def seg0_2 : Links := [(c0_4,c0_6)]
def blk0_3 : List Box := [c0_6,c0_7]
def seg0_3 : Links := [(c0_6,c0_7)]
def blk0_4 : List Box := [c0_8]
def seg0_4 : Links := []
def table0 : List Box := ((blk0_0++blk0_1)++(blk0_2++(blk0_3++blk0_4)))
def links0 : List (Box × Box) := ((seg0_0++seg0_1)++(seg0_2++(seg0_3++seg0_4)))
end Disk
