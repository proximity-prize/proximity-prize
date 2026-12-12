import ProximityPrize.SubmissionBinaryLower.BetaKernelTableB
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.PXLFullB
open Polynomial B6401Params B6407T4Rows B6407IntFarkas B6407Table4Common
open B6407Table4K B6407Table4NonK B6407UniformExclusion
set_option maxHeartbeats 5000000
set_option maxRecDepth 8500
def edge0 : SparseRow := ⟨[(9,16777216),(17,-33554432),(44,33554432),(32,33554432),(34,33554432),(33,41943040),(0,-16777216),(1,-16777216),(18,16777216),(3,16777216),(4,50331648),(36,-8388608),(35,-16777216),(11,-16777216)],120,8388608⟩
def edge1 : SparseRow := ⟨[(37,-8388608),(11,-8388608),(30,-8388608)],-8388488,8388608⟩
def edge2 : SparseRow := ⟨[(0,-33554432),(1,-33554432),(18,33554432),(26,-33554432),(2,33554432),(19,-33554432),(3,33554432),(27,33554432),(39,33554432),(29,-33554432),(16,-33554432),(17,-33554432),(4,33554432),(11,8388608),(12,-8388608),(10,16777216),(13,-16777216)],-33554312,8388608⟩
def edge3 : SparseRow := ⟨[(1,8388608),(27,8388608),(32,-8388608),(16,-8388608),(29,-8388608)],120,8388608⟩
def edge4 : SparseRow := ⟨[(37,8388608),(16,16777216),(9,41943040),(17,-33554432),(11,-8388608),(30,-8388608)],0,8388608⟩
def edge5 : SparseRow := ⟨[(37,-8388608),(16,-16777216),(9,-41943040),(17,33554432),(11,8388608),(30,8388608)],0,8388608⟩
def edge6 : SparseRow := ⟨[(0,-33554432),(1,-33554432),(18,33554432),(26,-33554432),(2,33554432),(19,-33554432),(3,33554432),(27,33554432),(39,33554432),(29,-33554432),(16,-33554432),(17,-33554432),(4,33554432),(11,16777216),(13,-16777216),(16,-16777216),(9,-41943040),(17,33554432)],-25165704,8388608⟩
def edge7 : SparseRow := ⟨[(1,8388608),(32,-8388608),(2,16777216),(19,-8388608),(3,33554432),(20,-8388608),(4,16777216),(16,-8388608),(13,-8388608)],120,8388608⟩
def edge8 : SparseRow := ⟨[(0,-8388608),(1,-8388608),(18,8388608),(26,-16777216),(2,46137344),(19,-46137344),(3,46137344),(20,-29360128),(27,41943040),(34,-20971520),(39,46137344),(29,-46137344),(16,-25165824),(31,-20971520),(17,-4194304),(4,16777216),(11,8388608),(30,-8388608)],120,8388608⟩
def edge9 : SparseRow := ⟨[(0,-8388608),(1,-8388608),(18,8388608),(26,-29360128),(2,33554432),(19,-33554432),(3,33554432),(20,8388608),(27,54525952),(34,20971520),(39,33554432),(29,-41943040),(16,-37748736),(17,-8388608),(4,41943040),(11,8388608),(30,-8388608)],120,8388608⟩
def edges (o : Fin 7) : List SparseRow := ![[edge4,edge5,edge7,edge8,edge9],[edge3,edge6,edge7,edge8],[edge2,edge3],[edge1],[edge0],[edge0],[edge0]] o
private def pick26 : List Pick := [(1,12),(2,12),(0,62),(0,64),(0,65)]
private theorem valid26 : checkPicks (nativeRows (.inr ⟨false,false,0,0⟩)) (edges 0) pick26 = true := by decide +kernel
private def pick27 : List Pick := [(0,63),(0,67),(0,62),(0,64)]
private theorem valid27 : checkPicks (nativeRows (.inr ⟨false,false,0,1⟩)) (edges 1) pick27 = true := by decide +kernel
private def pick28 : List Pick := [(0,67),(0,63)]
private theorem valid28 : checkPicks (nativeRows (.inr ⟨false,false,0,2⟩)) (edges 2) pick28 = true := by decide +kernel
private def pick29 : List Pick := [(0,65)]
private theorem valid29 : checkPicks (nativeRows (.inr ⟨false,false,0,3⟩)) (edges 3) pick29 = true := by decide +kernel
private def pick30 : List Pick := [(0,62)]
private theorem valid30 : checkPicks (nativeRows (.inr ⟨false,false,0,4⟩)) (edges 4) pick30 = true := by decide +kernel
private def pick31 : List Pick := [(0,62)]
private theorem valid31 : checkPicks (nativeRows (.inr ⟨false,false,0,5⟩)) (edges 5) pick31 = true := by decide +kernel
private def pick32 : List Pick := [(0,62)]
private theorem valid32 : checkPicks (nativeRows (.inr ⟨false,false,0,6⟩)) (edges 6) pick32 = true := by decide +kernel
private def pick33 : List Pick := [(1,12),(2,12),(0,62),(0,64),(0,65)]
private theorem valid33 : checkPicks (nativeRows (.inr ⟨false,false,1,0⟩)) (edges 0) pick33 = true := by decide +kernel
private def pick34 : List Pick := [(0,63),(0,67),(0,62),(0,64)]
private theorem valid34 : checkPicks (nativeRows (.inr ⟨false,false,1,1⟩)) (edges 1) pick34 = true := by decide +kernel
private def pick35 : List Pick := [(0,67),(0,63)]
private theorem valid35 : checkPicks (nativeRows (.inr ⟨false,false,1,2⟩)) (edges 2) pick35 = true := by decide +kernel
private def pick36 : List Pick := [(0,65)]
private theorem valid36 : checkPicks (nativeRows (.inr ⟨false,false,1,3⟩)) (edges 3) pick36 = true := by decide +kernel
private def pick37 : List Pick := [(0,62)]
private theorem valid37 : checkPicks (nativeRows (.inr ⟨false,false,1,4⟩)) (edges 4) pick37 = true := by decide +kernel
private def pick38 : List Pick := [(0,62)]
private theorem valid38 : checkPicks (nativeRows (.inr ⟨false,false,1,5⟩)) (edges 5) pick38 = true := by decide +kernel
private def pick39 : List Pick := [(0,62)]
private theorem valid39 : checkPicks (nativeRows (.inr ⟨false,false,1,6⟩)) (edges 6) pick39 = true := by decide +kernel
private def pick40 : List Pick := [(1,12),(2,12),(0,62),(0,64),(0,65)]
private theorem valid40 : checkPicks (nativeRows (.inr ⟨false,false,2,0⟩)) (edges 0) pick40 = true := by decide +kernel
private def pick41 : List Pick := [(0,63),(0,67),(0,62),(0,64)]
private theorem valid41 : checkPicks (nativeRows (.inr ⟨false,false,2,1⟩)) (edges 1) pick41 = true := by decide +kernel
private def pick42 : List Pick := [(0,67),(0,63)]
private theorem valid42 : checkPicks (nativeRows (.inr ⟨false,false,2,2⟩)) (edges 2) pick42 = true := by decide +kernel
private def pick43 : List Pick := [(0,65)]
private theorem valid43 : checkPicks (nativeRows (.inr ⟨false,false,2,3⟩)) (edges 3) pick43 = true := by decide +kernel
private def pick44 : List Pick := [(0,62)]
private theorem valid44 : checkPicks (nativeRows (.inr ⟨false,false,2,4⟩)) (edges 4) pick44 = true := by decide +kernel
private def pick45 : List Pick := [(0,62)]
private theorem valid45 : checkPicks (nativeRows (.inr ⟨false,false,2,5⟩)) (edges 5) pick45 = true := by decide +kernel
private def pick46 : List Pick := [(0,62)]
private theorem valid46 : checkPicks (nativeRows (.inr ⟨false,false,2,6⟩)) (edges 6) pick46 = true := by decide +kernel
private def pick47 : List Pick := [(1,13),(2,13),(0,60),(0,62),(0,63)]
private theorem valid47 : checkPicks (nativeRows (.inr ⟨false,true,0,0⟩)) (edges 0) pick47 = true := by decide +kernel
private def pick48 : List Pick := [(0,61),(0,65),(0,60),(0,62)]
private theorem valid48 : checkPicks (nativeRows (.inr ⟨false,true,0,1⟩)) (edges 1) pick48 = true := by decide +kernel
private def pick49 : List Pick := [(0,65),(0,61)]
private theorem valid49 : checkPicks (nativeRows (.inr ⟨false,true,0,2⟩)) (edges 2) pick49 = true := by decide +kernel
private def pick50 : List Pick := [(0,63)]
private theorem valid50 : checkPicks (nativeRows (.inr ⟨false,true,0,3⟩)) (edges 3) pick50 = true := by decide +kernel
private def pick51 : List Pick := [(0,60)]
private theorem valid51 : checkPicks (nativeRows (.inr ⟨false,true,0,4⟩)) (edges 4) pick51 = true := by decide +kernel
private def pick52 : List Pick := [(0,60)]
private theorem valid52 : checkPicks (nativeRows (.inr ⟨false,true,0,5⟩)) (edges 5) pick52 = true := by decide +kernel
private def pick53 : List Pick := [(0,60)]
private theorem valid53 : checkPicks (nativeRows (.inr ⟨false,true,0,6⟩)) (edges 6) pick53 = true := by decide +kernel
private def pick54 : List Pick := [(1,13),(2,13),(0,60),(0,62),(0,63)]
private theorem valid54 : checkPicks (nativeRows (.inr ⟨false,true,1,0⟩)) (edges 0) pick54 = true := by decide +kernel
private def pick55 : List Pick := [(0,61),(0,65),(0,60),(0,62)]
private theorem valid55 : checkPicks (nativeRows (.inr ⟨false,true,1,1⟩)) (edges 1) pick55 = true := by decide +kernel
private def pick56 : List Pick := [(0,65),(0,61)]
private theorem valid56 : checkPicks (nativeRows (.inr ⟨false,true,1,2⟩)) (edges 2) pick56 = true := by decide +kernel
private def pick57 : List Pick := [(0,63)]
private theorem valid57 : checkPicks (nativeRows (.inr ⟨false,true,1,3⟩)) (edges 3) pick57 = true := by decide +kernel
private def pick58 : List Pick := [(0,60)]
private theorem valid58 : checkPicks (nativeRows (.inr ⟨false,true,1,4⟩)) (edges 4) pick58 = true := by decide +kernel
private def pick59 : List Pick := [(0,60)]
private theorem valid59 : checkPicks (nativeRows (.inr ⟨false,true,1,5⟩)) (edges 5) pick59 = true := by decide +kernel
private def pick60 : List Pick := [(0,60)]
private theorem valid60 : checkPicks (nativeRows (.inr ⟨false,true,1,6⟩)) (edges 6) pick60 = true := by decide +kernel
private def pick61 : List Pick := [(1,13),(2,13),(0,60),(0,62),(0,63)]
private theorem valid61 : checkPicks (nativeRows (.inr ⟨false,true,2,0⟩)) (edges 0) pick61 = true := by decide +kernel
private def pick62 : List Pick := [(0,61),(0,65),(0,60),(0,62)]
private theorem valid62 : checkPicks (nativeRows (.inr ⟨false,true,2,1⟩)) (edges 1) pick62 = true := by decide +kernel
private def pick63 : List Pick := [(0,65),(0,61)]
private theorem valid63 : checkPicks (nativeRows (.inr ⟨false,true,2,2⟩)) (edges 2) pick63 = true := by decide +kernel
private def pick64 : List Pick := [(0,63)]
private theorem valid64 : checkPicks (nativeRows (.inr ⟨false,true,2,3⟩)) (edges 3) pick64 = true := by decide +kernel
private def pick65 : List Pick := [(0,60)]
private theorem valid65 : checkPicks (nativeRows (.inr ⟨false,true,2,4⟩)) (edges 4) pick65 = true := by decide +kernel
private def pick66 : List Pick := [(0,60)]
private theorem valid66 : checkPicks (nativeRows (.inr ⟨false,true,2,5⟩)) (edges 5) pick66 = true := by decide +kernel
private def pick67 : List Pick := [(0,60)]
private theorem valid67 : checkPicks (nativeRows (.inr ⟨false,true,2,6⟩)) (edges 6) pick67 = true := by decide +kernel
private def pick68 : List Pick := [(1,13),(2,13),(0,61),(0,63),(0,64)]
private theorem valid68 : checkPicks (nativeRows (.inr ⟨true,false,0,0⟩)) (edges 0) pick68 = true := by decide +kernel
private def pick69 : List Pick := [(0,62),(0,66),(0,61),(0,63)]
private theorem valid69 : checkPicks (nativeRows (.inr ⟨true,false,0,1⟩)) (edges 1) pick69 = true := by decide +kernel
private def pick70 : List Pick := [(0,66),(0,62)]
private theorem valid70 : checkPicks (nativeRows (.inr ⟨true,false,0,2⟩)) (edges 2) pick70 = true := by decide +kernel
private def pick71 : List Pick := [(0,64)]
private theorem valid71 : checkPicks (nativeRows (.inr ⟨true,false,0,3⟩)) (edges 3) pick71 = true := by decide +kernel
private def pick72 : List Pick := [(0,61)]
private theorem valid72 : checkPicks (nativeRows (.inr ⟨true,false,0,4⟩)) (edges 4) pick72 = true := by decide +kernel
private def pick73 : List Pick := [(0,61)]
private theorem valid73 : checkPicks (nativeRows (.inr ⟨true,false,0,5⟩)) (edges 5) pick73 = true := by decide +kernel
private def pick74 : List Pick := [(0,61)]
private theorem valid74 : checkPicks (nativeRows (.inr ⟨true,false,0,6⟩)) (edges 6) pick74 = true := by decide +kernel
private def pick75 : List Pick := [(1,13),(2,13),(0,61),(0,63),(0,64)]
private theorem valid75 : checkPicks (nativeRows (.inr ⟨true,false,1,0⟩)) (edges 0) pick75 = true := by decide +kernel
private def pick76 : List Pick := [(0,62),(0,66),(0,61),(0,63)]
private theorem valid76 : checkPicks (nativeRows (.inr ⟨true,false,1,1⟩)) (edges 1) pick76 = true := by decide +kernel
private def pick77 : List Pick := [(0,66),(0,62)]
private theorem valid77 : checkPicks (nativeRows (.inr ⟨true,false,1,2⟩)) (edges 2) pick77 = true := by decide +kernel
private def pick78 : List Pick := [(0,64)]
private theorem valid78 : checkPicks (nativeRows (.inr ⟨true,false,1,3⟩)) (edges 3) pick78 = true := by decide +kernel
private def pick79 : List Pick := [(0,61)]
private theorem valid79 : checkPicks (nativeRows (.inr ⟨true,false,1,4⟩)) (edges 4) pick79 = true := by decide +kernel
private def pick80 : List Pick := [(0,61)]
private theorem valid80 : checkPicks (nativeRows (.inr ⟨true,false,1,5⟩)) (edges 5) pick80 = true := by decide +kernel
private def pick81 : List Pick := [(0,61)]
private theorem valid81 : checkPicks (nativeRows (.inr ⟨true,false,1,6⟩)) (edges 6) pick81 = true := by decide +kernel
private def pick82 : List Pick := [(1,13),(2,13),(0,61),(0,63),(0,64)]
private theorem valid82 : checkPicks (nativeRows (.inr ⟨true,false,2,0⟩)) (edges 0) pick82 = true := by decide +kernel
private def pick83 : List Pick := [(0,62),(0,66),(0,61),(0,63)]
private theorem valid83 : checkPicks (nativeRows (.inr ⟨true,false,2,1⟩)) (edges 1) pick83 = true := by decide +kernel
private def pick84 : List Pick := [(0,66),(0,62)]
private theorem valid84 : checkPicks (nativeRows (.inr ⟨true,false,2,2⟩)) (edges 2) pick84 = true := by decide +kernel
private def pick85 : List Pick := [(0,64)]
private theorem valid85 : checkPicks (nativeRows (.inr ⟨true,false,2,3⟩)) (edges 3) pick85 = true := by decide +kernel
private def pick86 : List Pick := [(0,61)]
private theorem valid86 : checkPicks (nativeRows (.inr ⟨true,false,2,4⟩)) (edges 4) pick86 = true := by decide +kernel
private def pick87 : List Pick := [(0,61)]
private theorem valid87 : checkPicks (nativeRows (.inr ⟨true,false,2,5⟩)) (edges 5) pick87 = true := by decide +kernel
private def pick88 : List Pick := [(0,61)]
private theorem valid88 : checkPicks (nativeRows (.inr ⟨true,false,2,6⟩)) (edges 6) pick88 = true := by decide +kernel
private def pick89 : List Pick := [(1,14),(2,14),(0,59),(0,61),(0,62)]
private theorem valid89 : checkPicks (nativeRows (.inr ⟨true,true,0,0⟩)) (edges 0) pick89 = true := by decide +kernel
private def pick90 : List Pick := [(0,60),(0,64),(0,59),(0,61)]
private theorem valid90 : checkPicks (nativeRows (.inr ⟨true,true,0,1⟩)) (edges 1) pick90 = true := by decide +kernel
private def pick91 : List Pick := [(0,64),(0,60)]
private theorem valid91 : checkPicks (nativeRows (.inr ⟨true,true,0,2⟩)) (edges 2) pick91 = true := by decide +kernel
private def pick92 : List Pick := [(0,62)]
private theorem valid92 : checkPicks (nativeRows (.inr ⟨true,true,0,3⟩)) (edges 3) pick92 = true := by decide +kernel
private def pick93 : List Pick := [(0,59)]
private theorem valid93 : checkPicks (nativeRows (.inr ⟨true,true,0,4⟩)) (edges 4) pick93 = true := by decide +kernel
private def pick94 : List Pick := [(0,59)]
private theorem valid94 : checkPicks (nativeRows (.inr ⟨true,true,0,5⟩)) (edges 5) pick94 = true := by decide +kernel
private def pick95 : List Pick := [(0,59)]
private theorem valid95 : checkPicks (nativeRows (.inr ⟨true,true,0,6⟩)) (edges 6) pick95 = true := by decide +kernel
private def pick96 : List Pick := [(1,14),(2,14),(0,59),(0,61),(0,62)]
private theorem valid96 : checkPicks (nativeRows (.inr ⟨true,true,1,0⟩)) (edges 0) pick96 = true := by decide +kernel
private def pick97 : List Pick := [(0,60),(0,64),(0,59),(0,61)]
private theorem valid97 : checkPicks (nativeRows (.inr ⟨true,true,1,1⟩)) (edges 1) pick97 = true := by decide +kernel
private def pick98 : List Pick := [(0,64),(0,60)]
private theorem valid98 : checkPicks (nativeRows (.inr ⟨true,true,1,2⟩)) (edges 2) pick98 = true := by decide +kernel
private def pick99 : List Pick := [(0,62)]
private theorem valid99 : checkPicks (nativeRows (.inr ⟨true,true,1,3⟩)) (edges 3) pick99 = true := by decide +kernel
private def pick100 : List Pick := [(0,59)]
private theorem valid100 : checkPicks (nativeRows (.inr ⟨true,true,1,4⟩)) (edges 4) pick100 = true := by decide +kernel
private def pick101 : List Pick := [(0,59)]
private theorem valid101 : checkPicks (nativeRows (.inr ⟨true,true,1,5⟩)) (edges 5) pick101 = true := by decide +kernel
private def pick102 : List Pick := [(0,59)]
private theorem valid102 : checkPicks (nativeRows (.inr ⟨true,true,1,6⟩)) (edges 6) pick102 = true := by decide +kernel
private def pick103 : List Pick := [(1,14),(2,14),(0,59),(0,61),(0,62)]
private theorem valid103 : checkPicks (nativeRows (.inr ⟨true,true,2,0⟩)) (edges 0) pick103 = true := by decide +kernel
private def pick104 : List Pick := [(0,60),(0,64),(0,59),(0,61)]
private theorem valid104 : checkPicks (nativeRows (.inr ⟨true,true,2,1⟩)) (edges 1) pick104 = true := by decide +kernel
private def pick105 : List Pick := [(0,64),(0,60)]
private theorem valid105 : checkPicks (nativeRows (.inr ⟨true,true,2,2⟩)) (edges 2) pick105 = true := by decide +kernel
private def pick106 : List Pick := [(0,62)]
private theorem valid106 : checkPicks (nativeRows (.inr ⟨true,true,2,3⟩)) (edges 3) pick106 = true := by decide +kernel
private def pick107 : List Pick := [(0,59)]
private theorem valid107 : checkPicks (nativeRows (.inr ⟨true,true,2,4⟩)) (edges 4) pick107 = true := by decide +kernel
private def pick108 : List Pick := [(0,59)]
private theorem valid108 : checkPicks (nativeRows (.inr ⟨true,true,2,5⟩)) (edges 5) pick108 = true := by decide +kernel
private def pick109 : List Pick := [(0,59)]
private theorem valid109 : checkPicks (nativeRows (.inr ⟨true,true,2,6⟩)) (edges 6) pick109 = true := by decide +kernel
theorem project (r v : Bool) (q : Fin 3) (o : Fin 7) (x : Fin 49 → ℚ)
    (ub : ∀ t ∈ (nativeRows (.inr ⟨r, v, q.val, o.val⟩)).1.toList, RowSatLe x t)
    (eq : ∀ t ∈ (nativeRows (.inr ⟨r, v, q.val, o.val⟩)).2.toList, RowSatEq x t) :
    ∀ t ∈ edges o, RowSatLe x t := by
  cases r <;> cases v <;> fin_cases q <;> fin_cases o
  · exact checkPicks_sound x _ ub eq _ pick26 valid26
  · exact checkPicks_sound x _ ub eq _ pick27 valid27
  · exact checkPicks_sound x _ ub eq _ pick28 valid28
  · exact checkPicks_sound x _ ub eq _ pick29 valid29
  · exact checkPicks_sound x _ ub eq _ pick30 valid30
  · exact checkPicks_sound x _ ub eq _ pick31 valid31
  · exact checkPicks_sound x _ ub eq _ pick32 valid32
  · exact checkPicks_sound x _ ub eq _ pick33 valid33
  · exact checkPicks_sound x _ ub eq _ pick34 valid34
  · exact checkPicks_sound x _ ub eq _ pick35 valid35
  · exact checkPicks_sound x _ ub eq _ pick36 valid36
  · exact checkPicks_sound x _ ub eq _ pick37 valid37
  · exact checkPicks_sound x _ ub eq _ pick38 valid38
  · exact checkPicks_sound x _ ub eq _ pick39 valid39
  · exact checkPicks_sound x _ ub eq _ pick40 valid40
  · exact checkPicks_sound x _ ub eq _ pick41 valid41
  · exact checkPicks_sound x _ ub eq _ pick42 valid42
  · exact checkPicks_sound x _ ub eq _ pick43 valid43
  · exact checkPicks_sound x _ ub eq _ pick44 valid44
  · exact checkPicks_sound x _ ub eq _ pick45 valid45
  · exact checkPicks_sound x _ ub eq _ pick46 valid46
  · exact checkPicks_sound x _ ub eq _ pick47 valid47
  · exact checkPicks_sound x _ ub eq _ pick48 valid48
  · exact checkPicks_sound x _ ub eq _ pick49 valid49
  · exact checkPicks_sound x _ ub eq _ pick50 valid50
  · exact checkPicks_sound x _ ub eq _ pick51 valid51
  · exact checkPicks_sound x _ ub eq _ pick52 valid52
  · exact checkPicks_sound x _ ub eq _ pick53 valid53
  · exact checkPicks_sound x _ ub eq _ pick54 valid54
  · exact checkPicks_sound x _ ub eq _ pick55 valid55
  · exact checkPicks_sound x _ ub eq _ pick56 valid56
  · exact checkPicks_sound x _ ub eq _ pick57 valid57
  · exact checkPicks_sound x _ ub eq _ pick58 valid58
  · exact checkPicks_sound x _ ub eq _ pick59 valid59
  · exact checkPicks_sound x _ ub eq _ pick60 valid60
  · exact checkPicks_sound x _ ub eq _ pick61 valid61
  · exact checkPicks_sound x _ ub eq _ pick62 valid62
  · exact checkPicks_sound x _ ub eq _ pick63 valid63
  · exact checkPicks_sound x _ ub eq _ pick64 valid64
  · exact checkPicks_sound x _ ub eq _ pick65 valid65
  · exact checkPicks_sound x _ ub eq _ pick66 valid66
  · exact checkPicks_sound x _ ub eq _ pick67 valid67
  · exact checkPicks_sound x _ ub eq _ pick68 valid68
  · exact checkPicks_sound x _ ub eq _ pick69 valid69
  · exact checkPicks_sound x _ ub eq _ pick70 valid70
  · exact checkPicks_sound x _ ub eq _ pick71 valid71
  · exact checkPicks_sound x _ ub eq _ pick72 valid72
  · exact checkPicks_sound x _ ub eq _ pick73 valid73
  · exact checkPicks_sound x _ ub eq _ pick74 valid74
  · exact checkPicks_sound x _ ub eq _ pick75 valid75
  · exact checkPicks_sound x _ ub eq _ pick76 valid76
  · exact checkPicks_sound x _ ub eq _ pick77 valid77
  · exact checkPicks_sound x _ ub eq _ pick78 valid78
  · exact checkPicks_sound x _ ub eq _ pick79 valid79
  · exact checkPicks_sound x _ ub eq _ pick80 valid80
  · exact checkPicks_sound x _ ub eq _ pick81 valid81
  · exact checkPicks_sound x _ ub eq _ pick82 valid82
  · exact checkPicks_sound x _ ub eq _ pick83 valid83
  · exact checkPicks_sound x _ ub eq _ pick84 valid84
  · exact checkPicks_sound x _ ub eq _ pick85 valid85
  · exact checkPicks_sound x _ ub eq _ pick86 valid86
  · exact checkPicks_sound x _ ub eq _ pick87 valid87
  · exact checkPicks_sound x _ ub eq _ pick88 valid88
  · exact checkPicks_sound x _ ub eq _ pick89 valid89
  · exact checkPicks_sound x _ ub eq _ pick90 valid90
  · exact checkPicks_sound x _ ub eq _ pick91 valid91
  · exact checkPicks_sound x _ ub eq _ pick92 valid92
  · exact checkPicks_sound x _ ub eq _ pick93 valid93
  · exact checkPicks_sound x _ ub eq _ pick94 valid94
  · exact checkPicks_sound x _ ub eq _ pick95 valid95
  · exact checkPicks_sound x _ ub eq _ pick96 valid96
  · exact checkPicks_sound x _ ub eq _ pick97 valid97
  · exact checkPicks_sound x _ ub eq _ pick98 valid98
  · exact checkPicks_sound x _ ub eq _ pick99 valid99
  · exact checkPicks_sound x _ ub eq _ pick100 valid100
  · exact checkPicks_sound x _ ub eq _ pick101 valid101
  · exact checkPicks_sound x _ ub eq _ pick102 valid102
  · exact checkPicks_sound x _ ub eq _ pick103 valid103
  · exact checkPicks_sound x _ ub eq _ pick104 valid104
  · exact checkPicks_sound x _ ub eq _ pick105 valid105
  · exact checkPicks_sound x _ ub eq _ pick106 valid106
  · exact checkPicks_sound x _ ub eq _ pick107 valid107
  · exact checkPicks_sound x _ ub eq _ pick108 valid108
  · exact checkPicks_sound x _ ub eq _ pick109 valid109
theorem realize {D : KerD45Data} (S : KerD45Syzygy D) (K : KerD45KData S)
    (window : Window D) :
    ∃ o : Fin 7, ∀ row ∈ edges o, RowSatLe (pointB S K) row := by
  classical
  obtain ⟨c0,c1,L,hc0,hN,hd,hL,_,h1,h2,_,_⟩ := Ndom_decomp
  obtain ⟨br,hq,ho,x,hx,nn,_,_,_,_,_,_,_,_,_,_,ub,eq⟩ :=
    geometryFromData_vector S K c0 c1 L hc0 hN hd hL h1 h2
      5242874 1048575 28 5 0 1 1 1 (by decide) (by decide) (by decide) (by decide)
      Window.lower window.upper (by simpa using window.gapLo) (by omega)
  subst x
  refine ⟨⟨br.odeCase,ho⟩, project br.rGt br.vCancel ⟨br.q1Case,hq⟩ ⟨br.odeCase,ho⟩ _ ?_ ?_⟩
  · intro row h
    exact (ub row h).2
  · intro row h
    exact (eq row h).2
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.PXLFullB
