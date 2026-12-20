import ProximityPrize.SubmissionLower.Anchor25QCertTypes

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

abbrev Ceiling := Nat × Nat × Nat × Nat

namespace Rated

variable (count : Nat) (book : Nat → BankSpec)
def checkIntervalCore (mLo mHi hMax : Nat) (allowBonus : Bool) (D_t w_t u_t A_t : Nat)
    (yTbl pTbl : Nat → BTree Nat × BTree Nat) (ySt pSt : Nat → Nat × Nat × Nat × Nat)
    (d r h expectedLo : Nat) (iv : AQInterval) : Bool :=
  if !Nat.ble (iv.bankIdx + 1) count then false
  else
    let bk := book iv.bankIdx
    let L_bk := bk.L
    let D2 := bk.D - d
    let w2 := bk.w - r
    let u2 := bk.u - h
    let tierOk :=
      Nat.ble bk.D D_t && Nat.ble bk.w w_t && Nat.ble bk.u u_t && Nat.ble bk.A A_t &&
      Nat.ble d bk.D && Nat.ble r bk.w && Nat.ble h bk.u &&
      Nat.ble bk.w bk.D && Nat.ble w2 D2 && Nat.ble aMax7014 bk.A && Nat.ble (bk.D + bk.w) bk.L
    let bonusOk :=
      match iv.bonusMode with
      | 0 => true
      | 1 => allowBonus && (r == 2) && (h == 1) && Nat.ble d 4 && (iv.b0 == 0) && (iv.b1 == 0)
      | 2 => allowBonus && (r == 2) && (h == 1) && ((d == 4) || (d == 5)) && (iv.b0 == 0) && (iv.b1 == 0)
      | 3 => (r == 4) && ((d == 11) || (d == 12)) && ((h == 1) || (h == 2))
      | _ => false
    let wOk :=
      Nat.ble iv.s (SMAX - 1) &&
      (iv.lo == expectedLo) &&
      Nat.ble iv.lo iv.hi &&
      Nat.ble (iv.c * iv.hi + 1) (iv.s * T7014) &&
      Nat.ble ((iv.s * T7014 - iv.c * iv.lo) + L_bk * mHi + hMax + 1) p7014
    if !(tierOk && bonusOk && wOk) then false
    else
      let (yB, yT) := yTbl iv.bankIdx
      let (pB, pT) := pTbl iv.bankIdx
      let (yR, yN, yI0, yJ) := ySt iv.bankIdx
      let (pR, pN, pI0, _) := pSt iv.bankIdx
      let fee1 : Int := (bk.D : Int) * ((L_bk : Int) * yR - yN) -
        (D2 : Int) * (((L_bk - (d + r) : Nat) : Int) * pR - pN)
      let fee2 : Int := (yJ : Int) - ((bk.A + 1 - aMax7014 : Nat) : Int) * pR
      let fee : Int := anchorPoleFee iv.directPole fee1 fee2 yJ
      let (a1p1, a1p2, a1p3) : Int × Int × Int :=
        match iv.mode with
        | 0 => let (m, t) := evalMaxPair yB yT pB pT bk.D bk.w bk.A D2 w2 d r iv.s iv.c 1 iv.b0; (m, t, 0)
        | 1 => let (m, e) := evalBonus1 yB yT pB pT bk.D bk.w bk.A D2 w2 d r iv.s iv.c 1; (m, e, 0)
        | _ => evalBonus2 yB yT pB pT bk.D bk.w bk.A D2 w2 d r iv.s iv.c 1
      let (a2p1, a2p2, a2p3) : Int × Int × Int :=
        match iv.mode with
        | 0 => let (m, t) := evalMaxPair yB yT pB pT bk.D bk.w bk.A D2 w2 d r iv.s iv.c aMax7014 iv.b1; (m, t, 0)
        | 1 => let (m, e) := evalBonus1 yB yT pB pT bk.D bk.w bk.A D2 w2 d r iv.s iv.c aMax7014; (m, e, 0)
        | _ => evalBonus2 yB yT pB pT bk.D bk.w bk.A D2 w2 d r iv.s iv.c aMax7014
      let d1Lo := evalEndpointDelta bk mLo mHi yR yN yI0 pR pN pI0 fee D2 w2 u2 d r iv.s iv.c 1 iv.mode iv.b0 a1p1 a1p2 a1p3 iv.lo iv.directPole
      let d1Hi := evalEndpointDelta bk mLo mHi yR yN yI0 pR pN pI0 fee D2 w2 u2 d r iv.s iv.c 1 iv.mode iv.b0 a1p1 a1p2 a1p3 iv.hi iv.directPole
      let d2Lo := evalEndpointDelta bk mLo mHi yR yN yI0 pR pN pI0 fee D2 w2 u2 d r iv.s iv.c aMax7014 iv.mode iv.b1 a2p1 a2p2 a2p3 iv.lo iv.directPole
      let d2Hi := evalEndpointDelta bk mLo mHi yR yN yI0 pR pN pI0 fee D2 w2 u2 d r iv.s iv.c aMax7014 iv.mode iv.b1 a2p1 a2p2 a2p3 iv.hi iv.directPole
      decide (0 < d1Lo) && decide (0 < d1Hi) && decide (0 < d2Lo) && decide (0 < d2Hi)

def checkIntervalListCore (mLo mHi hMax : Nat) (allowBonus : Bool) (D_t w_t u_t A_t : Nat)
    (yTbl pTbl : Nat → BTree Nat × BTree Nat) (ySt pSt : Nat → Nat × Nat × Nat × Nat)
    (d r h : Nat) : Nat → List AQInterval → Bool
  | expectedLo, [] => expectedLo == hMax + 1
  | expectedLo, iv :: rest =>
    checkIntervalCore count book mLo mHi hMax allowBonus D_t w_t u_t A_t yTbl pTbl ySt pSt d r h expectedLo iv &&
    checkIntervalListCore mLo mHi hMax allowBonus D_t w_t u_t A_t yTbl pTbl ySt pSt d r h (iv.hi + 1) rest

/- Canonical (uncached) interval list check for a profile `(d, r, h)`. -/
def checkProfileCanon (low high limit : Nat) (cap : Ceiling) (d r h : Nat) (ivs : List AQInterval) : Bool :=
  let mLo := low
  let mHi := high
  let hMax := limit
  let (D_t, w_t, u_t, A_t) := cap
  checkIntervalListCore count book mLo mHi hMax true D_t w_t u_t A_t
    (fun i => let bk := book i; buildWUTables bk.w bk.u)
    (fun i => let bk := book i; buildWUTables (bk.w - r) (bk.u - h))
    (fun i => let bk := book i; statsWU bk.D bk.w bk.u)
    (fun i => let bk := book i; statsWU (bk.D - d) (bk.w - r) (bk.u - h))
    d r h (lamStartExact d r mLo mHi) ivs

/- Compositional cache bridge: if cached tables/stats agree on all banks used by `ivs`,
checking with fast literal tables implies `checkProfileCanon`. -/
variable {count} {book}

theorem checkIntervalCore_congr {mLo mHi hMax : Nat} {allowBonus : Bool} {D_t w_t u_t A_t : Nat}
    {yTbl1 yTbl2 pTbl1 pTbl2 : Nat → BTree Nat × BTree Nat}
    {ySt1 ySt2 pSt1 pSt2 : Nat → Nat × Nat × Nat × Nat}
    {d r h expectedLo : Nat} {iv : AQInterval}
    (hyT : yTbl1 iv.bankIdx = yTbl2 iv.bankIdx)
    (hpT : pTbl1 iv.bankIdx = pTbl2 iv.bankIdx)
    (hyS : ySt1 iv.bankIdx = ySt2 iv.bankIdx)
    (hpS : pSt1 iv.bankIdx = pSt2 iv.bankIdx) :
    checkIntervalCore count book mLo mHi hMax allowBonus D_t w_t u_t A_t yTbl1 pTbl1 ySt1 pSt1 d r h expectedLo iv =
    checkIntervalCore count book mLo mHi hMax allowBonus D_t w_t u_t A_t yTbl2 pTbl2 ySt2 pSt2 d r h expectedLo iv := by
  unfold checkIntervalCore
  dsimp only
  rw [hyT, hpT, hyS, hpS]

theorem checkIntervalListCore_of_cache {mLo mHi hMax : Nat} {allowBonus : Bool} {D_t w_t u_t A_t : Nat}
    {yTbl1 yTbl2 pTbl1 pTbl2 : Nat → BTree Nat × BTree Nat}
    {ySt1 ySt2 pSt1 pSt2 : Nat → Nat × Nat × Nat × Nat}
    {d r h expectedLo : Nat} {ivs : List AQInterval} {mask : Nat → Bool}
    (hhyT : ∀ i < count, yTbl1 i = yTbl2 i)
    (hhyS : ∀ i < count, ySt1 i = ySt2 i)
    (hmask : ivs.all (fun iv => mask iv.bankIdx) = true)
    (hhpT : ∀ i, mask i = true → pTbl1 i = pTbl2 i)
    (hhpS : ∀ i, mask i = true → pSt1 i = pSt2 i)
    (hok : checkIntervalListCore count book mLo mHi hMax allowBonus D_t w_t u_t A_t yTbl1 pTbl1 ySt1 pSt1 d r h expectedLo ivs = true) :
    checkIntervalListCore count book mLo mHi hMax allowBonus D_t w_t u_t A_t yTbl2 pTbl2 ySt2 pSt2 d r h expectedLo ivs = true := by
  induction ivs generalizing expectedLo with
  | nil => exact hok
  | cons iv rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hmask
    simp only [checkIntervalListCore, Bool.and_eq_true] at hok ⊢
    have hidx : iv.bankIdx < count := by
      have h1 := hok.1
      unfold checkIntervalCore at h1
      cases hb : Nat.ble (iv.bankIdx + 1) count
      · simp [hb] at h1
      · have := Nat.ble_eq.mp hb; omega
    refine ⟨?_, ih hmask.2 hok.2⟩
    rw [← checkIntervalCore_congr (hhyT iv.bankIdx hidx) (hhpT iv.bankIdx hmask.1)
      (hhyS iv.bankIdx hidx) (hhpS iv.bankIdx hmask.1)]
    exact hok.1

theorem checkProfileCanon_of_cache {low high limit : Nat} {cap : Ceiling} {d r h : Nat} {ivs : List AQInterval}
    {yTbl pTbl : Nat → BTree Nat × BTree Nat} {ySt pSt : Nat → Nat × Nat × Nat × Nat} {mask : Nat → Bool}
    (hhyT : ∀ i < count, yTbl i = let bk := book i; buildWUTables bk.w bk.u)
    (hhyS : ∀ i < count, ySt i = let bk := book i; statsWU bk.D bk.w bk.u)
    (hmask : ivs.all (fun iv => mask iv.bankIdx) = true)
    (hhpT : ∀ i, mask i = true → pTbl i = let bk := book i; buildWUTables (bk.w - r) (bk.u - h))
    (hhpS : ∀ i, mask i = true → pSt i = let bk := book i; statsWU (bk.D - d) (bk.w - r) (bk.u - h))
    (hok : checkIntervalListCore count book
      (low) (high) (limit)
      true
      (cap).1
      (cap).2.1
      (cap).2.2.1
      (cap).2.2.2
      yTbl pTbl ySt pSt d r h (lamStartExact d r (low) (high)) ivs = true) :
    checkProfileCanon count book low high limit cap d r h ivs = true := by
  unfold checkProfileCanon
  dsimp only
  exact checkIntervalListCore_of_cache hhyT hhyS hmask hhpT hhpS hok


end Rated

theorem listed_regular (mLo mHi hMax : Nat) (a : Bool) (D w u A : Nat)
    (yt pt : Nat → BTree Nat × BTree Nat) (ys ps : Nat → Nat × Nat × Nat × Nat)
    (d r h j : Nat) (ivs : List AQInterval) :
    Rated.checkIntervalListCore NUM_BANKS getBank mLo mHi hMax a D w u A yt pt ys ps d r h j ivs =
    checkIntervalListCore mLo mHi hMax a D w u A yt pt ys ps d r h j ivs := by
  induction ivs generalizing j with
  | nil => rfl
  | cons iv rest ih =>
    simp only [Rated.checkIntervalListCore, checkIntervalListCore, ih]
    rfl

theorem rated_regular (hi : Bool) (d r h : Nat) (ivs : List AQInterval)
    (ha : checkProfileCanon hi d r h ivs = true) :
    Rated.checkProfileCanon NUM_BANKS getBank (if hi then mLoHi else mLoLo)
      (if hi then mHiHi else mHiLo) (if hi then hMaxHi else hMaxLo)
      (if hi then tierBankHi d r h else tierBankLo d r h) d r h ivs = true := by
  unfold Rated.checkProfileCanon
  dsimp only
  rw [listed_regular]
  exact ha

end Koala7000.Anchor25QCert
