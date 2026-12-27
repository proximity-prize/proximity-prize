import ProximityPrize.SubmissionBinaryLower.AuxPrices70
import ProximityPrize.SubmissionBinaryLower.AuxCaps70
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option maxHeartbeats 1400000
set_option maxRecDepth 6600
open FifthJet
def alone70:Line53:=⟨261938463,242830696,-237387451,100000000,89415520,-53415097,-20495114,0,26230133,0,0,34459703,-93167253,16312825,7588362,4627385,4077824⟩
theorem auxInfo70 {m b ν y z:ℤ} (hr:Trial.Local .aux m b ν y)
 (mr:2≤m→0<ν→2*ν-2≤y) (nr:m=1→b=0→3≤ν→4≤y):
 Info solo70 m b ν y z:=by
 simp only[Trial.Local] at hr
 constructor<;>try simp[solo70]
 all_goals grind
theorem soloTotal70 {db dt δ R z K U y low b v a j c x S k i p L:ℤ}
 (cc:4*c≤4*z+y) (xx:4*x≤8*z+y)
 (hk:2*k=K) (hi:i≤low) (hl:L≤ -16) (db0:0≤db) (dt0:0≤dt) (del:0≤δ)
 (fee:2*S≤3*(4*z+y))
 (sum:0≤alone70.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-alone70.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j):
 ledgerAux70 R z K U y low b v:=by
 norm_num[alone70,Line53.val,Line53.offset] at sum
 unfold ledgerAux70
 have rat (x y:ℤ) (h:x≤y): (x:ℚ)≤y:=by exact_mod_cast h
 replace cc:=rat _ _ cc
 replace xx:=rat _ _ xx
 replace hi:=rat _ _ hi
 replace hl:=rat _ _ hl
 replace db0:=rat _ _ db0
 replace dt0:=rat _ _ dt0
 replace del:=rat _ _ del
 replace fee:=rat _ _ fee
 replace sum:=rat _ _ sum
 replace hk:=congrArg (Int.cast (R:=ℚ)) hk
 push_cast at *
 linarith only[cc,xx,hk,hi,hl,db0,dt0,del,fee,sum]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
