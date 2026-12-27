import ProximityPrize.SubmissionBinaryLower.Rate73
import ProximityPrize.SubmissionBinaryLower.Bill73
import ProximityPrize.SubmissionBinaryLower.OrderBills69
set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430

def Refund73 (x:ℕ→ℚ) (j l:ℕ) (db dp cash:ℕ) (m:ℤ) : Prop :=
 ∀ q:Rate73,Eligible73 q j l →
   ∃ i b v k r e w g a z0 c d bn spent:ℤ,∃ z:ℚ,
   Account x z i b v k r e w g a z0 c ∧
   d≤ -(2:ℤ)^l ∧ spent≤cash ∧
   (l+2=j → 8*(bn:ℚ)≤6*(x 18-x 19)+yDegree x) ∧
   q.due db dp≤q.K*k+q.R*(2*r+e)+q.W*(g-w)+q.E*e+q.G*g+q.I*i+q.V*v+q.L*d+
    q.M*m+q.P*spent+q.C*c+q.extra*bn

theorem scale73 {l k:ℕ} (h:(2:ℤ)^l=(2:ℤ)^k) : l=k := by
 exact (pow_right_strictMono₀ (by decide : (1:ℤ)<2)).injective h
variable {x:ℕ→ℚ} {j l db dp cash:ℕ} {m:ℤ}

theorem Refund73.Short (f:Refund73 x j l db dp cash m)
    (lj:l+3≤j) (sz:2≤l ∧ l≤3) :
    FloorLLShort70 x db dp cash := by
 unfold FloorLLShort70
 have al:l=2 ∨ l=3:=by omega
 rcases al with hl|hl
 ·left
  obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,spent,z,ac,dn,le,bc,p⟩:=f rate73a (by left;exact ⟨lj,.inl ⟨hl,rfl⟩⟩)
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
  have ds:d≤ -4:=dn.trans (neg_le_neg (pow_le_pow_right₀ (by decide : (1:ℤ)≤2) (show 2≤l by omega)))
  simp only [Rate73.due,rate73a] at p
  have pp:=Int.cast_le (R:=ℚ).mpr p
  have dd:=Int.cast_le (R:=ℚ).mpr ds
  have ll:=Int.cast_le (R:=ℚ).mpr le
  push_cast at pp dd ll
  simp only [qDegree,uDegree,yDegree] at ir ie ig ic
  linarith only [ii,iv,ik,ir,ie,iw,ig,ic,pp,dd,ll]
 ·right
  obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,spent,z,ac,dn,le,bc,p⟩:=f rate73b (by left;exact ⟨lj,.inr (.inl ⟨hl,rfl⟩)⟩)
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
  have ds:d≤ -8:=dn.trans (neg_le_neg (pow_le_pow_right₀ (by decide : (1:ℤ)≤2) (show 3≤l by omega)))
  simp only [Rate73.due,rate73b] at p
  have pp:=Int.cast_le (R:=ℚ).mpr p
  have dd:=Int.cast_le (R:=ℚ).mpr ds
  have ll:=Int.cast_le (R:=ℚ).mpr le
  push_cast at pp dd ll
  simp only [qDegree,uDegree,yDegree] at ir ie ig ic
  linarith only [ii,iv,ik,ir,ie,iw,ig,ic,pp,dd,ll]

theorem Refund73.Arc (f:Refund73 x j l db dp cash m)
    (lj:l+3≤j) (sz:4≤l) :
    FloorLLArc70 x db dp cash := by
 unfold FloorLLArc70
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,spent,z,ac,dn,le,bc,p⟩:=f rate73c (by left;exact ⟨lj,.inr (.inr ⟨by omega,rfl⟩)⟩)
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have ds:d≤ -16:=dn.trans (neg_le_neg (pow_le_pow_right₀ (by decide : (1:ℤ)≤2) (show 4≤l by omega)))
 simp only [Rate73.due,rate73c] at p
 have pp:=Int.cast_le (R:=ℚ).mpr p
 have dd:=Int.cast_le (R:=ℚ).mpr ds
 have ll:=Int.cast_le (R:=ℚ).mpr le
 push_cast at pp dd ll
 simp only [qDegree,uDegree,yDegree] at ir ie ig ic
 linarith only [ii,iv,ik,ir,ie,iw,ig,ic,pp,dd,ll]

theorem Refund73.Low (f:Refund73 x j l db dp cash m)
    (lj:l+3≤j) (sz:5≤l) :
    FloorLLLow70 x db dp cash := by
 unfold FloorLLLow70
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,spent,z,ac,dn,le,bc,p⟩:=f rate73c (by left;exact ⟨lj,.inr (.inr ⟨by omega,rfl⟩)⟩)
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have ds:d≤ -32:=dn.trans (neg_le_neg (pow_le_pow_right₀ (by decide : (1:ℤ)≤2) (show 5≤l by omega)))
 simp only [Rate73.due,rate73c] at p
 have pp:=Int.cast_le (R:=ℚ).mpr p
 have dd:=Int.cast_le (R:=ℚ).mpr ds
 have ll:=Int.cast_le (R:=ℚ).mpr le
 push_cast at pp dd ll
 simp only [qDegree,uDegree,yDegree] at ir ie ig ic
 linarith only [ii,iv,ik,ir,ie,iw,ig,ic,pp,dd,ll]

theorem Refund73.Deep (f:Refund73 x j l db dp cash m)
    (lj:l+3≤j) (sz:6≤l) :
    FloorLLDeep70 x db dp cash := by
 unfold FloorLLDeep70
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,spent,z,ac,dn,le,bc,p⟩:=f rate73c (by left;exact ⟨lj,.inr (.inr ⟨by omega,rfl⟩)⟩)
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have ds:d≤ -64:=dn.trans (neg_le_neg (pow_le_pow_right₀ (by decide : (1:ℤ)≤2) (show 6≤l by omega)))
 simp only [Rate73.due,rate73c] at p
 have pp:=Int.cast_le (R:=ℚ).mpr p
 have dd:=Int.cast_le (R:=ℚ).mpr ds
 have ll:=Int.cast_le (R:=ℚ).mpr le
 push_cast at pp dd ll
 simp only [qDegree,uDegree,yDegree] at ir ie ig ic
 linarith only [ii,iv,ik,ir,ie,iw,ig,ic,pp,dd,ll]

theorem Refund73.Wide (f:Refund73 x j l db dp cash m)
    (lj:l+3≤j) (sz:7≤l) :
    FloorLLWide70 x db dp cash := by
 unfold FloorLLWide70
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,spent,z,ac,dn,le,bc,p⟩:=f rate73c (by left;exact ⟨lj,.inr (.inr ⟨by omega,rfl⟩)⟩)
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have ds:d≤ -128:=dn.trans (neg_le_neg (pow_le_pow_right₀ (by decide : (1:ℤ)≤2) (show 7≤l by omega)))
 simp only [Rate73.due,rate73c] at p
 have pp:=Int.cast_le (R:=ℚ).mpr p
 have dd:=Int.cast_le (R:=ℚ).mpr ds
 have ll:=Int.cast_le (R:=ℚ).mpr le
 push_cast at pp dd ll
 simp only [qDegree,uDegree,yDegree] at ir ie ig ic
 linarith only [ii,iv,ik,ir,ie,iw,ig,ic,pp,dd,ll]

theorem Refund73.Broad (f:Refund73 x j l db dp cash m)
    (lj:l+3≤j) (sz:4≤l) :
    FloorLLBroad70 x db dp cash := by
 unfold FloorLLBroad70
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,spent,z,ac,dn,le,bc,p⟩:=f rate73c (by left;exact ⟨lj,.inr (.inr ⟨by omega,rfl⟩)⟩)
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have ds:d≤ -16:=dn.trans (neg_le_neg (pow_le_pow_right₀ (by decide : (1:ℤ)≤2) (show 4≤l by omega)))
 simp only [Rate73.due,rate73c] at p
 have pp:=Int.cast_le (R:=ℚ).mpr p
 have dd:=Int.cast_le (R:=ℚ).mpr ds
 have ll:=Int.cast_le (R:=ℚ).mpr le
 push_cast at pp dd ll
 simp only [qDegree,uDegree,yDegree] at ir ie ig ic
 linarith only [ii,iv,ik,ir,ie,iw,ig,ic,pp,dd,ll]

theorem Refund73.EdgeLine1 (f:Refund73 x j l db dp cash m)
    (lj:l+2=j) (sz:l=3) :
    FloorEdgeLine1 x db dp cash := by
 unfold FloorEdgeLine1
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,spent,z,ac,dn,le,bc,p⟩:=f rate73d (by right;exact ⟨lj,.inl ⟨sz,rfl⟩⟩)
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have ds:d≤ -8:=dn.trans (neg_le_neg (pow_le_pow_right₀ (by decide : (1:ℤ)≤2) (show 3≤l by omega)))
 simp only [Rate73.due,rate73d] at p
 have pp:=Int.cast_le (R:=ℚ).mpr p
 have dd:=Int.cast_le (R:=ℚ).mpr ds
 have ll:=Int.cast_le (R:=ℚ).mpr le
 push_cast at pp dd ll
 specialize bc lj
 simp only [qDegree,uDegree,yDegree] at ir ie ig ic bc
 linarith only [ii,iv,ik,ir,ie,iw,ig,ic,pp,dd,ll,bc]

theorem Refund73.EdgeLine6 (f:Refund73 x j l db dp cash m)
    (lj:l+2=j) (sz:l=4) :
    FloorEdgeLine6 x db dp cash := by
 unfold FloorEdgeLine6
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,spent,z,ac,dn,le,bc,p⟩:=f rate73e (by right;exact ⟨lj,.inr (.inl ⟨sz,rfl⟩)⟩)
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have ds:d≤ -16:=dn.trans (neg_le_neg (pow_le_pow_right₀ (by decide : (1:ℤ)≤2) (show 4≤l by omega)))
 simp only [Rate73.due,rate73e] at p
 have pp:=Int.cast_le (R:=ℚ).mpr p
 have dd:=Int.cast_le (R:=ℚ).mpr ds
 have ll:=Int.cast_le (R:=ℚ).mpr le
 push_cast at pp dd ll
 specialize bc lj
 simp only [qDegree,uDegree,yDegree] at ir ie ig ic bc
 linarith only [ii,iv,ik,ir,ie,iw,ig,ic,pp,dd,ll,bc]

theorem Refund73.EdgeLine7 (f:Refund73 x j l db dp cash m)
    (lj:l+2=j) (sz:l=4) :
    FloorEdgeLine7 x db dp cash := by
 unfold FloorEdgeLine7
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,spent,z,ac,dn,le,bc,p⟩:=f rate73e (by right;exact ⟨lj,.inr (.inl ⟨sz,rfl⟩)⟩)
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have ds:d≤ -16:=dn.trans (neg_le_neg (pow_le_pow_right₀ (by decide : (1:ℤ)≤2) (show 4≤l by omega)))
 simp only [Rate73.due,rate73e] at p
 have pp:=Int.cast_le (R:=ℚ).mpr p
 have dd:=Int.cast_le (R:=ℚ).mpr ds
 have ll:=Int.cast_le (R:=ℚ).mpr le
 push_cast at pp dd ll
 specialize bc lj
 simp only [qDegree,uDegree,yDegree] at ir ie ig ic bc
 linarith only [ii,iv,ik,ir,ie,iw,ig,ic,pp,dd,ll,bc]

theorem Refund73.EdgeLine8 (f:Refund73 x j l db dp cash m)
    (lj:l+2=j) (sz:l=5) (mass:5*(m:ℚ)≤400+2*yDegree x) :
    FloorEdgeLine8 x db dp cash := by
 unfold FloorEdgeLine8
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,spent,z,ac,dn,le,bc,p⟩:=f rate73f (by right;exact ⟨lj,.inr (.inr (.inl ⟨sz,.inl rfl⟩))⟩)
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have ds:d≤ -32:=dn.trans (neg_le_neg (pow_le_pow_right₀ (by decide : (1:ℤ)≤2) (show 5≤l by omega)))
 simp only [Rate73.due,rate73f] at p
 have pp:=Int.cast_le (R:=ℚ).mpr p
 have dd:=Int.cast_le (R:=ℚ).mpr ds
 have ll:=Int.cast_le (R:=ℚ).mpr le
 push_cast at pp dd ll
 specialize bc lj
 simp only [qDegree,uDegree,yDegree] at ir ie ig ic bc mass
 linarith only [ii,iv,ik,ir,ie,iw,ig,ic,pp,dd,ll,bc,mass]

theorem Refund73.EdgeLine9 (f:Refund73 x j l db dp cash m)
    (lj:l+2=j) (sz:l=5) :
    FloorEdgeLine9 x db dp cash := by
 unfold FloorEdgeLine9
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,spent,z,ac,dn,le,bc,p⟩:=f rate73g (by right;exact ⟨lj,.inr (.inr (.inl ⟨sz,.inr rfl⟩))⟩)
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have ds:d≤ -32:=dn.trans (neg_le_neg (pow_le_pow_right₀ (by decide : (1:ℤ)≤2) (show 5≤l by omega)))
 simp only [Rate73.due,rate73g] at p
 have pp:=Int.cast_le (R:=ℚ).mpr p
 have dd:=Int.cast_le (R:=ℚ).mpr ds
 have ll:=Int.cast_le (R:=ℚ).mpr le
 push_cast at pp dd ll
 specialize bc lj
 simp only [qDegree,uDegree,yDegree] at ir ie ig ic bc
 linarith only [ii,iv,ik,ir,ie,iw,ig,ic,pp,dd,ll,bc]

theorem Refund73.EdgeLine10 (f:Refund73 x j l db dp cash m)
    (lj:l+2=j) (sz:l=6) :
    FloorEdgeLine10 x db dp cash := by
 unfold FloorEdgeLine10
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,spent,z,ac,dn,le,bc,p⟩:=f rate73h (by right;exact ⟨lj,.inr (.inr (.inr ⟨by omega,rfl⟩))⟩)
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have ds:d≤ -64:=dn.trans (neg_le_neg (pow_le_pow_right₀ (by decide : (1:ℤ)≤2) (show 6≤l by omega)))
 simp only [Rate73.due,rate73h] at p
 have pp:=Int.cast_le (R:=ℚ).mpr p
 have dd:=Int.cast_le (R:=ℚ).mpr ds
 have ll:=Int.cast_le (R:=ℚ).mpr le
 push_cast at pp dd ll
 specialize bc lj
 simp only [qDegree,uDegree,yDegree] at ir ie ig ic bc
 linarith only [ii,iv,ik,ir,ie,iw,ig,ic,pp,dd,ll,bc]

theorem Refund73.EdgeLine11 (f:Refund73 x j l db dp cash m)
    (lj:l+2=j) (sz:l=6) :
    FloorEdgeLine11 x db dp cash := by
 unfold FloorEdgeLine11
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,spent,z,ac,dn,le,bc,p⟩:=f rate73h (by right;exact ⟨lj,.inr (.inr (.inr ⟨by omega,rfl⟩))⟩)
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have ds:d≤ -64:=dn.trans (neg_le_neg (pow_le_pow_right₀ (by decide : (1:ℤ)≤2) (show 6≤l by omega)))
 simp only [Rate73.due,rate73h] at p
 have pp:=Int.cast_le (R:=ℚ).mpr p
 have dd:=Int.cast_le (R:=ℚ).mpr ds
 have ll:=Int.cast_le (R:=ℚ).mpr le
 push_cast at pp dd ll
 specialize bc lj
 simp only [qDegree,uDegree,yDegree] at ir ie ig ic bc
 linarith only [ii,iv,ik,ir,ie,iw,ig,ic,pp,dd,ll,bc]

theorem Refund73.EdgeLine12 (f:Refund73 x j l db dp cash m)
    (lj:l+2=j) (sz:l=7) :
    FloorEdgeLine12 x db dp cash := by
 unfold FloorEdgeLine12
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,spent,z,ac,dn,le,bc,p⟩:=f rate73h (by right;exact ⟨lj,.inr (.inr (.inr ⟨by omega,rfl⟩))⟩)
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have ds:d≤ -128:=dn.trans (neg_le_neg (pow_le_pow_right₀ (by decide : (1:ℤ)≤2) (show 7≤l by omega)))
 simp only [Rate73.due,rate73h] at p
 have pp:=Int.cast_le (R:=ℚ).mpr p
 have dd:=Int.cast_le (R:=ℚ).mpr ds
 have ll:=Int.cast_le (R:=ℚ).mpr le
 push_cast at pp dd ll
 specialize bc lj
 simp only [qDegree,uDegree,yDegree] at ir ie ig ic bc
 linarith only [ii,iv,ik,ir,ie,iw,ig,ic,pp,dd,ll,bc]

theorem Refund73.EdgeLine13 (f:Refund73 x j l db dp cash m)
    (lj:l+2=j) (sz:l=7) :
    FloorEdgeLine13 x db dp cash := by
 unfold FloorEdgeLine13
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,spent,z,ac,dn,le,bc,p⟩:=f rate73h (by right;exact ⟨lj,.inr (.inr (.inr ⟨by omega,rfl⟩))⟩)
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have ds:d≤ -128:=dn.trans (neg_le_neg (pow_le_pow_right₀ (by decide : (1:ℤ)≤2) (show 7≤l by omega)))
 simp only [Rate73.due,rate73h] at p
 have pp:=Int.cast_le (R:=ℚ).mpr p
 have dd:=Int.cast_le (R:=ℚ).mpr ds
 have ll:=Int.cast_le (R:=ℚ).mpr le
 push_cast at pp dd ll
 specialize bc lj
 simp only [qDegree,uDegree,yDegree] at ir ie ig ic bc
 linarith only [ii,iv,ik,ir,ie,iw,ig,ic,pp,dd,ll,bc]

theorem Refund73.EdgeLine14 (f:Refund73 x j l db dp cash m)
    (lj:l+2=j) (sz:l=8) :
    FloorEdgeLine14 x db dp cash := by
 unfold FloorEdgeLine14
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,spent,z,ac,dn,le,bc,p⟩:=f rate73h (by right;exact ⟨lj,.inr (.inr (.inr ⟨by omega,rfl⟩))⟩)
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have ds:d≤ -256:=dn.trans (neg_le_neg (pow_le_pow_right₀ (by decide : (1:ℤ)≤2) (show 8≤l by omega)))
 simp only [Rate73.due,rate73h] at p
 have pp:=Int.cast_le (R:=ℚ).mpr p
 have dd:=Int.cast_le (R:=ℚ).mpr ds
 have ll:=Int.cast_le (R:=ℚ).mpr le
 push_cast at pp dd ll
 specialize bc lj
 simp only [qDegree,uDegree,yDegree] at ir ie ig ic bc
 linarith only [ii,iv,ik,ir,ie,iw,ig,ic,pp,dd,ll,bc]

theorem Refund73.EdgeLine15 (f:Refund73 x j l db dp cash m)
    (lj:l+2=j) (sz:8≤l) :
    FloorEdgeLine15 x db dp cash := by
 unfold FloorEdgeLine15
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,spent,z,ac,dn,le,bc,p⟩:=f rate73h (by right;exact ⟨lj,.inr (.inr (.inr ⟨by omega,rfl⟩))⟩)
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have ds:d≤ -256:=dn.trans (neg_le_neg (pow_le_pow_right₀ (by decide : (1:ℤ)≤2) (show 8≤l by omega)))
 simp only [Rate73.due,rate73h] at p
 have pp:=Int.cast_le (R:=ℚ).mpr p
 have dd:=Int.cast_le (R:=ℚ).mpr ds
 have ll:=Int.cast_le (R:=ℚ).mpr le
 push_cast at pp dd ll
 specialize bc lj
 simp only [qDegree,uDegree,yDegree] at ir ie ig ic bc
 linarith only [ii,iv,ik,ir,ie,iw,ig,ic,pp,dd,ll,bc]
end ProximityPrize.SubmissionBinaryLower.T60
