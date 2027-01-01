import Thin
namespace Disk
def c4_0 : Box := ⟨⟨0,⟨form 0 0 0 0,form 0 0 0 0⟩,form 28 4 0 0,⟨⟨0,0⟩,[0],[],[],0,0⟩,(.tip 0)⟩,⟨form 0 0 1 0,form (-1) 0 1 0⟩,⟨form (-3) 2 1 0,form 1 (-1) 1 0⟩⟩
def c4_1 : Box := ⟨⟨1,⟨form 0 0 0 0,form 0 0 0 0⟩,form 28 4 0 0,⟨⟨0,0⟩,[3],[],[],0,0⟩,(.tip 1)⟩,⟨form 0 0 1 0,form (-1) 0 1 0⟩,⟨form (-3) 2 1 0,form 1 (-1) 1 0⟩⟩
def c4_2 : Box := ⟨⟨2,⟨form 0 0 0 0,form 0 0 0 0⟩,form 28 4 0 0,⟨⟨0,0⟩,[6],[],[],0,0⟩,(.tip 2)⟩,⟨form 0 0 1 0,form (-1) 0 1 0⟩,⟨form (-3) 2 1 0,form 1 (-1) 1 0⟩⟩
def c4_3 : Box := ⟨⟨0,⟨form 20 0 (-10) 10,form (-20) 0 10 (-10)⟩,form 16 8 0 0,⟨⟨1,-1⟩,[7,2],[5],[1],1,2⟩,(.merge 5 (.tip 1) (.tip 2))⟩,⟨form 0 0 1 0,form (-28) 16 20 (-10)⟩,⟨form (-3) 2 1 0,form 1 (-1) 1 0⟩⟩
def c4_4 : Box := ⟨⟨1,⟨form 0 0 0 0,form 60 (-20) (-40) 30⟩,form (-24) 28 60 (-40),⟨⟨0,1⟩,[2,4],[1],[2],1,1⟩,(.merge 1 (.tip 2) (.tip 0))⟩,⟨form 0 0 1 0,form 32 (-24) (-40) 30⟩,⟨form (-3) 2 1 0,form 1 (-1) 1 0⟩⟩
def c4_5 : Box := ⟨⟨0,⟨form 0 0 10 0,form (-60) 20 30 (-30)⟩,form (-56) 52 100 (-70),⟨⟨1,-2⟩,[6,0,2],[4,5],[2,2],2,2⟩,(.merge 5 (.merge 1 (.tip 2) (.tip 0)) (.tip 2))⟩,⟨form 0 0 1 0,form 32 (-24) (-40) 30⟩,⟨form (-3) 2 1 0,form 1 (-1) 1 0⟩⟩
def c4_6 : Box := ⟨⟨1,⟨form 0 0 0 0,form 20 0 (-20) 20⟩,form 4 12 40 (-30),⟨⟨0,1⟩,[2,3,6],[0,2],[3,1],1,3⟩,(.merge 0 (.tip 2) (.merge 5 (.tip 1) (.tip 2)))⟩,⟨form 0 0 1 0,form (-28) 16 20 (-10)⟩,⟨form (-12) 4 20 0,form 1 (-1) 1 0⟩⟩
def c4_7 : Box := ⟨⟨0,⟨form 0 0 10 0,form (-20) 0 10 (-20)⟩,form (-68) 56 100 (-70),⟨⟨1,-2⟩,[6,7,2,2],[3,5,5],[3,1,4],2,2⟩,(.merge 5 (.merge 0 (.tip 2) (.merge 5 (.tip 1) (.tip 2))) (.tip 2))⟩,⟨form (-72) 44 60 (-30),form (-28) 16 20 (-10)⟩,⟨form (-12) 4 20 0,form 1 (-1) 1 0⟩⟩
def c4_8 : Box := ⟨⟨1,⟨form 0 0 0 0,form 0 0 0 10⟩,form (-48) 56 120 (-90),⟨⟨0,1⟩,[2,2,4,6],[5,1,2],[4,2,2],1,3⟩,(.merge 5 (.tip 2) (.merge 5 (.merge 1 (.tip 2) (.tip 0)) (.tip 2)))⟩,⟨form (-76) 52 120 (-80),form 32 (-24) (-40) 30⟩,⟨form 8 (-16) 20 20,form 1 (-1) 1 0⟩⟩
def c4_9 : Box := ⟨⟨2,⟨form 20 (-20) 0 (-10),form 0 0 0 0⟩,form 92 (-44) 40 (-30),⟨⟨-1,0⟩,[4,6,7,2],[2,3,5],[2,3,1],2,4⟩,(.merge 2 (.tip 0) (.merge 0 (.tip 2) (.merge 5 (.tip 1) (.tip 2))))⟩,⟨form 0 0 1 0,form (-28) 16 20 (-10)⟩,⟨form (-12) 4 20 0,form 1 (-1) 1 0⟩⟩
def c4_10 : Box := ⟨⟨2,⟨form 0 (-20) 10 (-20),form 20 0 (-10) 10⟩,form 52 (-24) 60 (-40),⟨⟨-2,1⟩,[3,6,6,0],[2,2,4],[1,4,2],3,2⟩,(.merge 2 (.merge 5 (.tip 1) (.tip 2)) (.merge 1 (.tip 2) (.tip 0)))⟩,⟨form 16 (-12) 60 (-30),form 32 (-24) (-40) 30⟩,⟨form 8 (-16) 20 20,form 1 (-1) 1 0⟩⟩
def c4_11 : Box := ⟨⟨2,⟨form 20 (-20) (-10) (-10),form 60 (-20) (-30) 30⟩,form 32 (-24) 80 (-50),⟨⟨-2,2⟩,[2,4,6,7],[1,2,3],[2,2,3],4,1⟩,(.merge 3 (.merge 5 (.merge 1 (.tip 2) (.tip 0)) (.tip 2)) (.tip 1))⟩,⟨form 68 (-56) (-20) 30,form 36 (-32) (-100) 80⟩,⟨form (-3) 2 1 0,form 1 (-1) 1 0⟩⟩
def c4_12 : Box := ⟨⟨0,⟨form (-40) 20 20 0,form 40 (-20) (-20) 0⟩,form (-20) 40 100 (-80),⟨⟨1,-1⟩,[7,0,2,3,6],[4,5,0,2],[3,2,3,1],1,6⟩,(.merge 4 (.tip 1) (.merge 2 (.tip 0) (.merge 0 (.tip 2) (.merge 5 (.tip 1) (.tip 2)))))⟩,⟨form (-8) (-4) 100 (-60),form (-28) 16 20 (-10)⟩,⟨form 4 (-28) 80 20,form (-88) 16 100 60⟩⟩
def c4_13 : Box := ⟨⟨2,⟨form 40 (-40) (-10) (-10),form 20 0 (-10) 10⟩,form 160 (-100) 0 0,⟨⟨-2,1⟩,[3,6,6,7,2],[2,2,3,5],[1,4,3,1],3,4⟩,(.merge 2 (.merge 5 (.tip 1) (.tip 2)) (.merge 0 (.tip 2) (.merge 5 (.tip 1) (.tip 2))))⟩,⟨form 84 (-68) 20 0,form (-28) 16 20 (-10)⟩,⟨form (-12) 4 20 0,form 1 (-1) 1 0⟩⟩
def c4_14 : Box := ⟨⟨0,⟨form (-20) 20 10 10,form (-40) 0 30 (-40)⟩,form (-52) 44 120 (-90),⟨⟨2,-2⟩,[6,0,0,2,3,6],[4,5,5,0,2],[2,4,2,3,1],2,6⟩,(.merge 5 (.merge 1 (.tip 2) (.tip 0)) (.merge 2 (.tip 0) (.merge 0 (.tip 2) (.merge 5 (.tip 1) (.tip 2)))))⟩,⟨form 0 0 1 0,form 64 (-48) (-40) 50⟩,⟨form (-12) 4 20 0,form 1 (-1) 1 0⟩⟩
def c4_15 : Box := ⟨⟨0,⟨form (-20) 20 10 10,form 0 (-20) 10 (-30)⟩,form (-64) 48 120 (-90),⟨⟨2,-2⟩,[6,7,2,0,2,3,6],[3,5,5,5,0,2],[3,1,6,2,3,1],2,6⟩,(.merge 5 (.merge 0 (.tip 2) (.merge 5 (.tip 1) (.tip 2))) (.merge 2 (.tip 0) (.merge 0 (.tip 2) (.merge 5 (.tip 1) (.tip 2)))))⟩,⟨form (-28) 16 100 (-50),form 36 (-32) (-20) 40⟩,⟨form (-12) 4 20 0,form 1 (-1) 1 0⟩⟩
def blk4_0 : List Box := [c4_0,c4_1]
def seg4_0 : Links := [(c4_0,c4_6),(c4_1,c4_2),(c4_1,c4_9)]
def blk4_1 : List Box := [c4_2,c4_3]
def seg4_1 : Links := [(c4_2,c4_0),(c4_2,c4_3),(c4_2,c4_5),(c4_2,c4_14),(c4_3,c4_4),(c4_3,c4_6)]
def blk4_2 : List Box := [c4_4,c4_5]
def seg4_2 : Links := [(c4_4,c4_2),(c4_4,c4_9),(c4_5,c4_1)]
def blk4_3 : List Box := [c4_6,c4_7]
def seg4_3 : Links := [(c4_6,c4_2),(c4_6,c4_9)]
def blk4_4 : List Box := [c4_8,c4_9]
def seg4_4 : Links := [(c4_8,c4_10),(c4_9,c4_14)]
def blk4_5 : List Box := [c4_10,c4_11]
def seg4_5 : Links := []
def blk4_6 : List Box := [c4_12,c4_13]
def seg4_6 : Links := [(c4_13,c4_5)]
def blk4_7 : List Box := [c4_14,c4_15]
def seg4_7 : Links := []
def table4 : List Box := (((blk4_0++blk4_1)++(blk4_2++blk4_3))++((blk4_4++blk4_5)++(blk4_6++blk4_7)))
def links4 : List (Box × Box) := (((seg4_0++seg4_1)++(seg4_2++seg4_3))++((seg4_4++seg4_5)++(seg4_6++seg4_7)))
end Disk
