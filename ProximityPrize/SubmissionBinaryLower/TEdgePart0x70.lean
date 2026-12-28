import ProximityPrize.SubmissionBinaryLower.ExtraEdge74
import ProximityPrize.SubmissionBinaryLower.Edge73row15_93
import ProximityPrize.SubmissionBinaryLower.MoreEdge72row5_72345
import ProximityPrize.SubmissionBinaryLower.TEdgeCost3x70
import ProximityPrize.SubmissionBinaryLower.TEdgeLedger70
import ProximityPrize.SubmissionBinaryLower.MoreEdge72row15_72275
import ProximityPrize.SubmissionBinaryLower.MoreEdge72row13_72043
import ProximityPrize.SubmissionBinaryLower.Edge73row6_94
import ProximityPrize.SubmissionBinaryLower.EdgeRefund6x72
import ProximityPrize.SubmissionBinaryLower.Edge73row11_94
import ProximityPrize.SubmissionBinaryLower.EdgeRefund8x72
import ProximityPrize.SubmissionBinaryLower.TEdgeCost9x70
set_option Elab.async false
set_option linter.all false
section ProofsTEdgePart0x70
set_option maxHeartbeats 3700000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
theorem kWA {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=16)):up6 x db dp fund:=by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyC (K0N (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyC] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -4 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 32<=y by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at cash ds low fee
 left;refine ⟨?_,?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 ux7 0 (K91 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ux7] at pay
  have a7:=Int.cast_le (R:=ℚ).mpr pay
  have a8:=Int.cast_le (R:=ℚ).mpr (show d<= -4 by omega)
  push_cast at a7 a8
  unfold xKB at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,a7,a8,bcap,fee,yd,refund]
 refine ⟨by linarith only[low,yd],?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
theorem kWB {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=32/\y<=18560/\3*m<=17408+1*y)):up6 x db dp fund:=by
 have a7:=kCq ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yh,uhy⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyD (K0P (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyD] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -8 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 64<=y by omega)
 have high:=Int.cast_le (R:=ℚ).mpr (show y<=18560 by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at cash ds low fee high
 right;left;refine ⟨a7,?_⟩;refine ⟨by linarith only[low,yd],by linarith only[high,yd],?_,?_,?_,?_,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxp (K0Q (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxp] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -8 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 64<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=18560 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvF (K0L (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvF] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -8 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 64<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=18560 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxo (K0O (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxo] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -8 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 64<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=18560 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvG (K0K (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvG] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -8 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 64<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=18560 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
theorem kWC {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=32/\18624<=y)):up6 x db dp fund:=by
 have a7:=kCj ac row
 have a8:=kCr ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyK (K0R (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyK] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -8 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 18624<=y by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at cash ds low fee
 right;right;left;refine ⟨a7,?_⟩;refine ⟨a8,?_⟩;refine ⟨by linarith only[low,yd],?_,?_,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvF (K0L (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvF] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -8 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 18624<=y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvG (K0K (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvG] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -8 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 18624<=y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
theorem kWD {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=64/\y<=2560)):up6 x db dp fund:=by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yh⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyL (K0M (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyL] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 128<=y by omega)
 have high:=Int.cast_le (R:=ℚ).mpr (show y<=2560 by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at cash ds low fee high
 right;right;right;left;refine ⟨by linarith only[low,yd],by linarith only[high,yd],?_,?_,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur1 (K4U (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ur1] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 128<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=2560 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur2 (K4T (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ur2] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 128<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=2560 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgePart0x70
section ProofsTEdgePart3x70
set_option maxHeartbeats 3700000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
theorem kWE {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=512/\1024<=y/\y<=3072/\8*m<=y-1016)):up6 x db dp fund:=by
 have aj:=kCg ac row
 have ai:=kCy ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyG (K0F (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyG] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -128 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 1024<=y by omega)
 have high:=Int.cast_le (R:=ℚ).mpr (show y<=3072 by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at cash ds low fee high
 right;right;right;right;right;right;right;right;right;right;right;right;left;refine ⟨aj,?_⟩;refine ⟨ai,?_⟩;refine ⟨?_,?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 ux9 1 (K90 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ux9] at pay
  have a8:=Int.cast_le (R:=ℚ).mpr pay
  have a9:=Int.cast_le (R:=ℚ).mpr (show d<= -128 by omega)
  push_cast at a8 a9
  unfold xKB at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,a8,a9,bcap,fee,yd,refund]
 refine ⟨⟨by linarith only[low,yd],by linarith only[high,yd],?_,?_,?_,?_⟩,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvD (K0A (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvD] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -128 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 1024<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=3072 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxj (K0G (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxj] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -128 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 1024<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=3072 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvE (K0z (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvE] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -128 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 1024<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=3072 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uyT 1 (K4Q (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uyT] at pay
  have a7:=Int.cast_le (R:=ℚ).mpr pay
  have ab:=Int.cast_le (R:=ℚ).mpr (show d<= -128 by omega)
  push_cast at a7 ab
  linarith only[ii,iv,ik,ir,ie,ig,ic,a7,ab,bcap,fee,yd,refund]
theorem kWF {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=512/\4096<=y)):up6 x db dp fund:=by
 have a9:=kCh ac row
 have ab:=kCz ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyH (K4P (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyH] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -128 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 4096<=y by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at cash ds low fee
 right;right;right;right;right;right;right;right;right;right;right;right;right;left;refine ⟨a9,?_⟩;refine ⟨ab,?_⟩;refine ⟨⟨by linarith only[low,yd],?_,?_,?_⟩,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvD (K0A (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvD] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -128 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 4096<=y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvE (K0z (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvE] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -128 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 4096<=y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uyU 2 (K4O (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uyU] at pay
  have a7:=Int.cast_le (R:=ℚ).mpr pay
  have a8:=Int.cast_le (R:=ℚ).mpr (show d<= -128 by omega)
  push_cast at a7 a8
  linarith only[ii,iv,ik,ir,ie,ig,ic,a7,a8,bcap,fee,yd,refund]
theorem kWG {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=1024/\2048<=y/\y<=2048/\1*m<=1+0*y)):up6 x db dp fund:=by
 have a9:=kCe ac row
 have ab:=kCA ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyI (K0B (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyI] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -256 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 2048<=y by omega)
 have high:=Int.cast_le (R:=ℚ).mpr (show y<=2048 by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at cash ds low fee high
 right;right;right;right;right;right;right;right;right;right;right;right;right;right;left;refine ⟨a9,?_⟩;refine ⟨ab,?_⟩;refine ⟨⟨by linarith only[low,yd],by linarith only[high,yd],?_,?_⟩,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxk (K0C (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxk] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -256 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 2048<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=2048 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uyV 1 (K4R (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uyV] at pay
  have a7:=Int.cast_le (R:=ℚ).mpr pay
  have a8:=Int.cast_le (R:=ℚ).mpr (show d<= -256 by omega)
  push_cast at a7 a8
  linarith only[ii,iv,ik,ir,ie,ig,ic,a7,a8,bcap,fee,yd,refund]
theorem kWH {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(1024<=H/\4096<=y)):up6 x db dp fund:=by
 have a9:=kCi ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyJ (K0D (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyJ] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -256 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 4096<=y by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at cash ds low fee
 right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;refine ⟨a9,?_⟩;refine ⟨?_,?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uyA 3 (K8Z (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uyA] at pay
  have a7:=Int.cast_le (R:=ℚ).mpr pay
  have a8:=Int.cast_le (R:=ℚ).mpr (show d<= -256 by omega)
  push_cast at a7 a8
  unfold xKB at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,a7,a8,bcap,fee,yd,refund]
 refine ⟨by linarith only[low,yd],?_,?_,?_,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxl (K0E (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxl] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -256 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 4096<=y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxm (K4N (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxm] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -256 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 4096<=y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxn (K4S (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxn] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -256 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 4096<=y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgePart3x70
section ProofsTEdgePart1x70
set_option maxHeartbeats 3700000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
theorem kWI {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=64/\2560<=y/\y<=9344/\20*m<=0+11*y)):up6 x db dp fund:=by
 have a7:=kCk ac row
 have a8:=kCs ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyM (K4V (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyM] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 2560<=y by omega)
 have high:=Int.cast_le (R:=ℚ).mpr (show y<=9344 by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at cash ds low fee high
 right;right;right;right;left;refine ⟨a7,?_⟩;refine ⟨a8,?_⟩;refine ⟨by linarith only[low,yd],by linarith only[high,yd],?_,?_,?_,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur7 (K27 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ur7] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 2560<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=9344 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur1 (K4U (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ur1] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 2560<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=9344 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur2 (K4T (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ur2] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 2560<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=9344 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
theorem kWJ {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=64/\9472<=y/\y<=11904/\25*m<=0+13*y)):up6 x db dp fund:=by
 have a9:=kCl ac row
 have ab:=kCt ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyN (K2d (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyN] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 9472<=y by omega)
 have high:=Int.cast_le (R:=ℚ).mpr (show y<=11904 by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at cash ds low fee high
 right;right;right;right;right;left;refine ⟨a9,?_⟩;refine ⟨ab,?_⟩;refine ⟨?_,?_,?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 utb 0 (K5g (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,utb] at pay
  have a7:=Int.cast_le (R:=ℚ).mpr pay
  have a8:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  push_cast at a7 a8
  unfold xKB at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,a7,a8,bcap,fee,yd,refund]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uvn 1 (K5h (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvn] at pay
  have a7:=Int.cast_le (R:=ℚ).mpr pay
  have a8:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  push_cast at a7 a8
  unfold xKB at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,a7,a8,bcap,fee,yd,refund]
 refine ⟨by linarith only[low,yd],by linarith only[high,yd],?_,?_,?_,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur7 (K27 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ur7] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 9472<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=11904 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur1 (K4U (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ur1] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 9472<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=11904 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur2 (K4T (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ur2] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 9472<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=11904 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
theorem kWK {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=64/\12032<=y/\y<=14208/\255*m<=13056+128*y)):up6 x db dp fund:=by
 have aj:=kCm ac row
 have ai:=kCu ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyO (K2f (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyO] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 12032<=y by omega)
 have high:=Int.cast_le (R:=ℚ).mpr (show y<=14208 by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at cash ds low fee high
 right;right;right;right;right;right;left;refine ⟨aj,?_⟩;refine ⟨ai,?_⟩;refine ⟨?_,?_,?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 utb 0 (K5g (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,utb] at pay
  have a7:=Int.cast_le (R:=ℚ).mpr pay
  have a8:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  push_cast at a7 a8
  unfold xKB at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,a7,a8,bcap,fee,yd,refund]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uvn 1 (K5h (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvn] at pay
  have a7:=Int.cast_le (R:=ℚ).mpr pay
  have a8:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  push_cast at a7 a8
  unfold xKB at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,a7,a8,bcap,fee,yd,refund]
 refine ⟨⟨by linarith only[low,yd],by linarith only[high,yd],?_,?_,?_,?_,?_⟩,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur7 (K27 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ur7] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 12032<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=14208 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur1 (K4U (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ur1] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 12032<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=14208 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvH (K28 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvH] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 12032<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=14208 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur2 (K4T (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ur2] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 12032<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=14208 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uyW 1 (K29 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uyW] at pay
  have a9:=Int.cast_le (R:=ℚ).mpr pay
  have ab:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  push_cast at a9 ab
  linarith only[ii,iv,ik,ir,ie,ig,ic,a9,ab,bcap,fee,yd,refund]
theorem kWL {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=64/\14336<=y)):up6 x db dp fund:=by
 have aj:=kCn ac row
 have ai:=kCv ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur7 (K27 (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,ur7] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 14336<=y by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at cash ds low fee
 right;right;right;right;right;right;right;left;refine ⟨aj,?_⟩;refine ⟨ai,?_⟩;refine ⟨?_,?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 utb 0 (K5g (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,utb] at pay
  have a8:=Int.cast_le (R:=ℚ).mpr pay
  have a9:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  push_cast at a8 a9
  unfold xKB at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,a8,a9,bcap,fee,yd,refund]
 refine ⟨⟨by linarith only[low,yd],?_,?_⟩,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvH (K28 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvH] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 14336<=y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uyX 2 (K2a (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uyX] at pay
  have a7:=Int.cast_le (R:=ℚ).mpr pay
  have ab:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  push_cast at a7 ab
  linarith only[ii,iv,ik,ir,ie,ig,ic,a7,ab,bcap,fee,yd,refund]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgePart1x70
section ProofsTEdgePart2x70
set_option maxHeartbeats 3700000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
theorem kWM {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=128/\256<=y/\y<=8192/\5*m<=400+2*y)):up6 x db dp fund:=by
 have aj:=kCo ac row
 have ai:=kCw ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyP (k_O (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyP] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -32 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 256<=y by omega)
 have high:=Int.cast_le (R:=ℚ).mpr (show y<=8192 by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at cash ds low fee high
 right;right;right;right;right;right;right;right;left;refine ⟨aj,?_⟩;refine ⟨ai,?_⟩;refine ⟨?_,?_,?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uyB 1 (K5j (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uyB] at pay
  have a7:=Int.cast_le (R:=ℚ).mpr pay
  have a8:=Int.cast_le (R:=ℚ).mpr (show d<= -32 by omega)
  push_cast at a7 a8
  unfold xKB at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,a7,a8,bcap,fee,yd,refund]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uvo 9 (K8Y (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvo] at pay
  have a7:=Int.cast_le (R:=ℚ).mpr pay
  have a8:=Int.cast_le (R:=ℚ).mpr (show d<= -32 by omega)
  push_cast at a7 a8
  unfold xKB at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,a7,a8,bcap,fee,yd,refund]
 refine ⟨⟨by linarith only[low,yd],by linarith only[high,yd],?_,?_,?_,?_,?_⟩,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxq (k_P (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxq] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -32 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 256<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=8192 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvI (k_G (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvI] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -32 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 256<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=8192 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvJ (K39 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvJ] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -32 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 256<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=8192 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvK (K3a (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvK] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -32 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 256<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=8192 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uyY 1 (K3b (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uyY] at pay
  have a9:=Int.cast_le (R:=ℚ).mpr pay
  have ab:=Int.cast_le (R:=ℚ).mpr (show d<= -32 by omega)
  push_cast at a9 ab
  linarith only[ii,iv,ik,ir,ie,ig,ic,a9,ab,bcap,fee,yd,refund]
theorem kWN {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=128/\8448<=y)):up6 x db dp fund:=by
 have ai:=kCp ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyQ (k_H (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyQ] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -32 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 8448<=y by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at cash ds low fee
 right;right;right;right;right;right;right;right;right;left;refine ⟨ai,?_⟩;refine ⟨?_,?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uvo 9 (K8Y (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvo] at pay
  have a8:=Int.cast_le (R:=ℚ).mpr pay
  have a9:=Int.cast_le (R:=ℚ).mpr (show d<= -32 by omega)
  push_cast at a8 a9
  unfold xKB at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,a8,a9,bcap,fee,yd,refund]
 refine ⟨⟨by linarith only[low,yd],?_,?_,?_,?_,?_⟩,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvI (k_G (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvI] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -32 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 8448<=y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxr (k_I (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxr] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -32 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 8448<=y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvJ (K39 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvJ] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -32 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 8448<=y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvK (K3a (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvK] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -32 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 8448<=y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uyZ 3 (K3d (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uyZ] at pay
  have a7:=Int.cast_le (R:=ℚ).mpr pay
  have ab:=Int.cast_le (R:=ℚ).mpr (show d<= -32 by omega)
  push_cast at a7 ab
  linarith only[ii,iv,ik,ir,ie,ig,ic,a7,ab,bcap,fee,yd,refund]
theorem kWO {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=256/\512<=y/\y<=3584/\3*m<=0+1*y)):up6 x db dp fund:=by
 have aj:=kCf ac row
 have ai:=kCx ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyE (k_L (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyE] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -64 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 512<=y by omega)
 have high:=Int.cast_le (R:=ℚ).mpr (show y<=3584 by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at cash ds low fee high
 right;right;right;right;right;right;right;right;right;right;left;refine ⟨aj,?_⟩;refine ⟨ai,?_⟩;refine ⟨?_,?_,?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 ux8 0 (K5i (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ux8] at pay
  have a7:=Int.cast_le (R:=ℚ).mpr pay
  have a8:=Int.cast_le (R:=ℚ).mpr (show d<= -64 by omega)
  push_cast at a7 a8
  unfold xKB at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,a7,a8,bcap,fee,yd,refund]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uvm 34 (K8X (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvm] at pay
  have a7:=Int.cast_le (R:=ℚ).mpr pay
  have a8:=Int.cast_le (R:=ℚ).mpr (show d<= -64 by omega)
  push_cast at a7 a8
  unfold xKB at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,a7,a8,bcap,fee,yd,refund]
 refine ⟨⟨by linarith only[low,yd],by linarith only[high,yd],?_,?_,?_⟩,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxg (k_M (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxg] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -64 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 512<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=3584 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxh (k_N (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxh] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -64 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 512<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=3584 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uyR 1 (K3c (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uyR] at pay
  have a9:=Int.cast_le (R:=ℚ).mpr pay
  have ab:=Int.cast_le (R:=ℚ).mpr (show d<= -64 by omega)
  push_cast at a9 ab
  linarith only[ii,iv,ik,ir,ie,ig,ic,a9,ab,bcap,fee,yd,refund]
theorem kWP {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=256/\4096<=y)):up6 x db dp fund:=by
 have ai:=kCB ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyF (k_J (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyF] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -64 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 4096<=y by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at cash ds low fee
 right;right;right;right;right;right;right;right;right;right;right;left;refine ⟨ai,?_⟩;refine ⟨?_,?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uvm 34 (K8X (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvm] at pay
  have a8:=Int.cast_le (R:=ℚ).mpr pay
  have a9:=Int.cast_le (R:=ℚ).mpr (show d<= -64 by omega)
  push_cast at a8 a9
  unfold xKB at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,a8,a9,bcap,fee,yd,refund]
 refine ⟨⟨by linarith only[low,yd],?_,?_⟩,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxi (k_K (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxi] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -64 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 4096<=y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uyS 2 (K3e (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uyS] at pay
  have a7:=Int.cast_le (R:=ℚ).mpr pay
  have ab:=Int.cast_le (R:=ℚ).mpr (show d<= -64 by omega)
  push_cast at a7 ab
  linarith only[ii,iv,ik,ir,ie,ig,ic,a7,ab,bcap,fee,yd,refund]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgePart2x70
