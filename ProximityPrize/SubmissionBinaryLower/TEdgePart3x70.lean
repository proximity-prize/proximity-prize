import ProximityPrize.SubmissionBinaryLower.TEdgeCost13x70
import ProximityPrize.SubmissionBinaryLower.TEdgeCost0x70
import ProximityPrize.SubmissionBinaryLower.TEdgeLedger70
set_option linter.all false
set_option maxHeartbeats 3700000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430

theorem edgeAccount12x70 {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ}
 (ac:EdgeLedger70 x h H y m db dp) (row:(H=512 ∧ 1024≤y ∧ y≤3072 ∧ 8*m≤y-1016)):EdgeBill70 x db dp:=by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,bound68⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due edgeRate12 (edgeRate12_good70 (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,edgeRate12] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -128 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 1024≤y by omega)
 have high:=Int.cast_le (R:=ℚ).mpr (show y≤3072 by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr bound68
 push_cast at cash ds low fee high
 right;right;right;right;right;right;right;right;right;right;right;right;left;refine ⟨by linarith only[low,yd],by linarith only[high,yd],?_,?_,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due auxRaterow12_29 (auxRaterow12_29_good70 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,auxRaterow12_29] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -128 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 1024≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤3072 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr bound68
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due auxRaterow12_83 (auxRaterow12_83_good70 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,auxRaterow12_83] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -128 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 1024≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤3072 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr bound68
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]

theorem edgeAccount13x70 {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ}
 (ac:EdgeLedger70 x h H y m db dp) (row:(H=512 ∧ 4096≤y)):EdgeBill70 x db dp:=by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due edgeRate13 (edgeRate13_good70 (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,edgeRate13] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -128 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 4096≤y by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at cash ds low fee
 right;right;right;right;right;right;right;right;right;right;right;right;right;left;refine ⟨by linarith only[low,yd],?_,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due auxRaterow12_29 (auxRaterow12_29_good70 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,auxRaterow12_29] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -128 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 4096≤y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]

theorem edgeAccount14x70 {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ}
 (ac:EdgeLedger70 x h H y m db dp) (row:(H=1024 ∧ 2048≤y ∧ y≤2048 ∧ 1*m≤1+0*y)):EdgeBill70 x db dp:=by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,bound68⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due edgeRate14 (edgeRate14_good70 (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,edgeRate14] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -256 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 2048≤y by omega)
 have high:=Int.cast_le (R:=ℚ).mpr (show y≤2048 by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr bound68
 push_cast at cash ds low fee high
 right;right;right;right;right;right;right;right;right;right;right;right;right;right;left;refine ⟨by linarith only[low,yd],by linarith only[high,yd],?_,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due auxRaterow14_83 (auxRaterow14_83_good70 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,auxRaterow14_83] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -256 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 2048≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤2048 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr bound68
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]

theorem edgeAccount15x70 {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ}
 (ac:EdgeLedger70 x h H y m db dp) (row:(1024≤H ∧ 4096≤y)):EdgeBill70 x db dp:=by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due edgeRate15 (edgeRate15_good70 (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,edgeRate15] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -256 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 4096≤y by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at cash ds low fee
 right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;refine ⟨by linarith only[low,yd],?_,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due auxRaterow15_29 (auxRaterow15_29_good70 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,auxRaterow15_29] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -256 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 4096≤y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]

end ProximityPrize.SubmissionBinaryLower.T60
