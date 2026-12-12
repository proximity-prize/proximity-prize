import ProximityPrize.SubmissionLower.Jet4_Low77Complete
import ProximityPrize.SubmissionLower.Jet4_Low77LeavesStore

noncomputable section
namespace Koala6977.Low.Primary
set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 14000
open Data
def tagChunk (i : Nat) := (List.range 32).all fun d => if 32*i+d<2295 then tagOK leaves (32*i+d) else true
theorem chunk0 : tagChunk 0=true := by decide +kernel
theorem chunk1 : tagChunk 1=true := by decide +kernel
theorem chunk2 : tagChunk 2=true := by decide +kernel
theorem chunk3 : tagChunk 3=true := by decide +kernel
theorem chunk4 : tagChunk 4=true := by decide +kernel
theorem chunk5 : tagChunk 5=true := by decide +kernel
theorem chunk6 : tagChunk 6=true := by decide +kernel
theorem chunk7 : tagChunk 7=true := by decide +kernel
theorem chunk8 : tagChunk 8=true := by decide +kernel
theorem chunk9 : tagChunk 9=true := by decide +kernel
theorem chunk10 : tagChunk 10=true := by decide +kernel
theorem chunk11 : tagChunk 11=true := by decide +kernel
theorem chunk12 : tagChunk 12=true := by decide +kernel
theorem chunk13 : tagChunk 13=true := by decide +kernel
theorem chunk14 : tagChunk 14=true := by decide +kernel
theorem chunk15 : tagChunk 15=true := by decide +kernel
theorem chunk16 : tagChunk 16=true := by decide +kernel
theorem chunk17 : tagChunk 17=true := by decide +kernel
theorem chunk18 : tagChunk 18=true := by decide +kernel
theorem chunk19 : tagChunk 19=true := by decide +kernel
theorem chunk20 : tagChunk 20=true := by decide +kernel
theorem chunk21 : tagChunk 21=true := by decide +kernel
theorem chunk22 : tagChunk 22=true := by decide +kernel
theorem chunk23 : tagChunk 23=true := by decide +kernel
theorem chunk24 : tagChunk 24=true := by decide +kernel
theorem chunk25 : tagChunk 25=true := by decide +kernel
theorem chunk26 : tagChunk 26=true := by decide +kernel
theorem chunk27 : tagChunk 27=true := by decide +kernel
theorem chunk28 : tagChunk 28=true := by decide +kernel
theorem chunk29 : tagChunk 29=true := by decide +kernel
theorem chunk30 : tagChunk 30=true := by decide +kernel
theorem chunk31 : tagChunk 31=true := by decide +kernel
theorem chunk32 : tagChunk 32=true := by decide +kernel
theorem chunk33 : tagChunk 33=true := by decide +kernel
theorem chunk34 : tagChunk 34=true := by decide +kernel
theorem chunk35 : tagChunk 35=true := by decide +kernel
theorem chunk36 : tagChunk 36=true := by decide +kernel
theorem chunk37 : tagChunk 37=true := by decide +kernel
theorem chunk38 : tagChunk 38=true := by decide +kernel
theorem chunk39 : tagChunk 39=true := by decide +kernel
theorem chunk40 : tagChunk 40=true := by decide +kernel
theorem chunk41 : tagChunk 41=true := by decide +kernel
theorem chunk42 : tagChunk 42=true := by decide +kernel
theorem chunk43 : tagChunk 43=true := by decide +kernel
theorem chunk44 : tagChunk 44=true := by decide +kernel
theorem chunk45 : tagChunk 45=true := by decide +kernel
theorem chunk46 : tagChunk 46=true := by decide +kernel
theorem chunk47 : tagChunk 47=true := by decide +kernel
theorem chunk48 : tagChunk 48=true := by decide +kernel
theorem chunk49 : tagChunk 49=true := by decide +kernel
theorem chunk50 : tagChunk 50=true := by decide +kernel
theorem chunk51 : tagChunk 51=true := by decide +kernel
theorem chunk52 : tagChunk 52=true := by decide +kernel
theorem chunk53 : tagChunk 53=true := by decide +kernel
theorem chunk54 : tagChunk 54=true := by decide +kernel
theorem chunk55 : tagChunk 55=true := by decide +kernel
theorem chunk56 : tagChunk 56=true := by decide +kernel
theorem chunk57 : tagChunk 57=true := by decide +kernel
theorem chunk58 : tagChunk 58=true := by decide +kernel
theorem chunk59 : tagChunk 59=true := by decide +kernel
theorem chunk60 : tagChunk 60=true := by decide +kernel
theorem chunk61 : tagChunk 61=true := by decide +kernel
theorem chunk62 : tagChunk 62=true := by decide +kernel
theorem chunk63 : tagChunk 63=true := by decide +kernel
theorem chunk64 : tagChunk 64=true := by decide +kernel
theorem chunk65 : tagChunk 65=true := by decide +kernel
theorem chunk66 : tagChunk 66=true := by decide +kernel
theorem chunk67 : tagChunk 67=true := by decide +kernel
theorem chunk68 : tagChunk 68=true := by decide +kernel
theorem chunk69 : tagChunk 69=true := by decide +kernel
theorem chunk70 : tagChunk 70=true := by decide +kernel
theorem chunk71 : tagChunk 71=true := by decide +kernel
theorem nonpersistent [Infinite K1_13_6.GenericField] : Claim := by
  apply claim_of_leaves certified leaves
  intro i hi
  have H (q : Nat) (hq : q<72) : tagChunk q=true := by
    interval_cases q
    · exact chunk0
    · exact chunk1
    · exact chunk2
    · exact chunk3
    · exact chunk4
    · exact chunk5
    · exact chunk6
    · exact chunk7
    · exact chunk8
    · exact chunk9
    · exact chunk10
    · exact chunk11
    · exact chunk12
    · exact chunk13
    · exact chunk14
    · exact chunk15
    · exact chunk16
    · exact chunk17
    · exact chunk18
    · exact chunk19
    · exact chunk20
    · exact chunk21
    · exact chunk22
    · exact chunk23
    · exact chunk24
    · exact chunk25
    · exact chunk26
    · exact chunk27
    · exact chunk28
    · exact chunk29
    · exact chunk30
    · exact chunk31
    · exact chunk32
    · exact chunk33
    · exact chunk34
    · exact chunk35
    · exact chunk36
    · exact chunk37
    · exact chunk38
    · exact chunk39
    · exact chunk40
    · exact chunk41
    · exact chunk42
    · exact chunk43
    · exact chunk44
    · exact chunk45
    · exact chunk46
    · exact chunk47
    · exact chunk48
    · exact chunk49
    · exact chunk50
    · exact chunk51
    · exact chunk52
    · exact chunk53
    · exact chunk54
    · exact chunk55
    · exact chunk56
    · exact chunk57
    · exact chunk58
    · exact chunk59
    · exact chunk60
    · exact chunk61
    · exact chunk62
    · exact chunk63
    · exact chunk64
    · exact chunk65
    · exact chunk66
    · exact chunk67
    · exact chunk68
    · exact chunk69
    · exact chunk70
    · exact chunk71
  have ok := List.all_eq_true.mp (H (i/32) (by omega)) (i%32) (List.mem_range.mpr (by omega))
  simpa only [Nat.div_add_mod,if_pos hi] using ok
end Koala6977.Low.Primary
