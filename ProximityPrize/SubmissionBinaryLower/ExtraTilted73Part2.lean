import ProximityPrize.SubmissionBinaryLower.TiltedCommon69
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uje
open ubl
open ubi uke
open ukM (A mult mult_le)
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000
set_option synthInstance.maxSize 1024
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucq
open ubt unw ueS uck ucK
open ukq (localWeight)
open up4 (Model)
open ukM (A mult mult_le)
open ubx (ufs)
open BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxHeartbeats 1700000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
def uAOY:Plan:=⟨(1203/100),(1569/128),2,10,10,6,9,12,0,97496475,12853236,910184790,10000000000,35260000007168,(687800271107/91622200930467840),⟨78125000,8680556,8680556,0,36349826,0,36349826,0⟩⟩
private theorem uBMr : Valid uAOY ∧ Priced uAOY :=
  ub9 uAOY (by decide +kernel) (ub8 uAOY ⟨0,0,0,36349826,36349826⟩ ⟨8680556,0,0,36349826,36349826⟩ (by decide +kernel))
theorem uDZV:Covers 10 6 9 12 0 (1203/100) (1569/128):=
  cover_leaf uAOY uBMr.1 uBMr.2
def uAOZ:Plan:=⟨(1569/128),(99/8),2,10,10,6,9,12,0,97250715,12976116,910184790,10000000000,35260000007168,(687085232387/91622200930467840),⟨78125000,8680556,8680556,0,36349826,0,36349826,0⟩⟩
private theorem uBMs : Valid uAOZ ∧ Priced uAOZ :=
  ub9 uAOZ (by decide +kernel) (ub8 uAOZ ⟨0,0,0,36349826,36349826⟩ ⟨8680556,0,0,36349826,36349826⟩ (by decide +kernel))
theorem uDZX:Covers 10 6 9 12 0 (1569/128) (99/8):=
  cover_leaf uAOZ uBMs.1 uBMs.2
def uAOa:Plan:=⟨(99/8),(1599/128),2,10,10,6,9,12,0,97004955,13098996,910184790,10000000000,35243333367680,(686370193667/91622200930467840),⟨0,0,0,0,27126736,5787037,27126736,482253⟩⟩
private theorem uBMt : Valid uAOa ∧ Priced uAOa :=
  ub9 uAOa (by decide +kernel) (ub8 uAOa ⟨0,0,5787037,27126735,27126736⟩ ⟨0,0,5787037,27126735,27126736⟩ (by decide +kernel))
theorem uDZY:Covers 10 6 9 12 0 (99/8) (1599/128):=
  cover_leaf uAOa uBMt.1 uBMt.2
theorem uDZW:Covers 10 6 9 12 0 (1569/128) (1599/128):= (join uDZX uDZY)
def uAOb:Plan:=⟨(1599/128),(407/32),2,10,10,6,9,12,0,96529819,13336564,906794900,10000000000,35243333367680,(9133170473/1217079512399872),⟨0,0,0,0,27126736,5787037,27126736,482253⟩⟩
private theorem uBMu : Valid uAOb ∧ Priced uAOb :=
  ub9 uAOb (by decide +kernel) (ub8 uAOb ⟨0,0,5787037,27126735,27126736⟩ ⟨0,0,5787037,27126735,27126736⟩ (by decide +kernel))
theorem uDZZ:Covers 10 6 9 12 0 (1599/128) (407/32):=
  cover_leaf uAOb uBMu.1 uBMu.2
def uAOca:Plan:=⟨(407/32),(3285/256),2,10,10,6,9,12,0,96292251,13455348,903430166,10000000000,35243333367680,(910458830477/121256344287182848),⟨0,0,0,0,27126736,5787037,27126736,482253⟩⟩
private theorem uAOca_ok68 : Valid uAOca ∧ Priced uAOca :=
  ub9 uAOca (by decide +kernel) (ub8 uAOca ⟨0,0,5787037,27126735,27126736⟩ ⟨0,0,5787037,27126735,27126736⟩ (by decide +kernel))
theorem uAOca_cover:Covers 10 6 9 12 0 (407/32) (3285/256):=
  cover_leaf uAOca uAOca_ok68.1 uAOca_ok68.2
def uAOcb:Plan:=⟨(3285/256),(1657/128),2,10,10,6,9,12,0,96054683,13574132,903430166,10000000000,35243333367680,(2728674155431/363769032861548544),⟨0,0,0,0,27126736,5787037,27126736,482253⟩⟩
private theorem uAOcb_ok68 : Valid uAOcb ∧ Priced uAOcb :=
  ub9 uAOcb (by decide +kernel) (ub8 uAOcb ⟨0,0,5787037,27126735,27126736⟩ ⟨0,0,5787037,27126735,27126736⟩ (by decide +kernel))
theorem uAOcb_cover:Covers 10 6 9 12 0 (3285/256) (1657/128):=
  cover_leaf uAOcb uAOcb_ok68.1 uAOcb_ok68.2
theorem uDZa:Covers 10 6 9 12 0 (407/32) (1657/128):=join uAOca_cover uAOcb_cover
def uAOda:Plan:=⟨(1657/128),(1671/128),2,10,10,6,9,12,0,95825309,13688819,900090311,10000000000,35243333367680,(2726065026181/362424229611700224),⟨0,0,0,0,27126736,5787037,27126736,482253⟩⟩
private theorem uAOda_ok68 : Valid uAOda ∧ Priced uAOda :=
  ub9 uAOda (by decide +kernel) (ub8 uAOda ⟨0,0,5787037,27126735,27126736⟩ ⟨0,0,5787037,27126735,27126736⟩ (by decide +kernel))
theorem uAOda_cover:Covers 10 6 9 12 0 (1657/128) (1671/128):=
  cover_leaf uAOda uAOda_ok68.1 uAOda_ok68.2
def uAOdb:Plan:=⟨(1671/128),(1685/128),2,10,10,6,9,12,0,95595933,13803507,900090311,10000000000,35243333367680,(907818624727/120808076537233408),⟨0,0,0,0,27126736,5787037,27126736,482253⟩⟩
private theorem uAOdb_ok68 : Valid uAOdb ∧ Priced uAOdb :=
  ub9 uAOdb (by decide +kernel) (ub8 uAOdb ⟨0,0,5787037,27126735,27126736⟩ ⟨0,0,5787037,27126735,27126736⟩ (by decide +kernel))
theorem uAOdb_cover:Covers 10 6 9 12 0 (1671/128) (1685/128):=
  cover_leaf uAOdb uAOdb_ok68.1 uAOdb_ok68.2
theorem uDZb:Covers 10 6 9 12 0 (1657/128) (1685/128):=join uAOda_cover uAOdb_cover
def uAOea:Plan:=⟨(1685/128),(3397/256),2,10,10,6,9,12,0,95374749,13914099,896775058,10000000000,35243333367680,(4072838777333/541633998653227008),⟨0,0,0,0,27126736,5787037,27126736,482253⟩⟩
private theorem uAOea_ok68 : Valid uAOea ∧ Priced uAOea :=
  ub9 uAOea (by decide +kernel) (ub8 uAOea ⟨0,0,5787037,27126735,27126736⟩ ⟨0,0,5787037,27126735,27126736⟩ (by decide +kernel))
theorem uAOea_cover:Covers 10 6 9 12 0 (1685/128) (3397/256):=
  cover_leaf uAOea uAOea_ok68.1 uAOea_ok68.2
def uAOeb:Plan:=⟨(3397/256),(107/8),2,10,10,6,9,12,0,95153565,14024691,896775058,10000000000,35243333367680,(239361535909/31860823450189824),⟨0,0,0,0,27126736,5787037,27126736,482253⟩⟩
private theorem uAOeb_ok68 : Valid uAOeb ∧ Priced uAOeb :=
  ub9 uAOeb (by decide +kernel) (ub8 uAOeb ⟨0,0,5787037,27126735,27126736⟩ ⟨0,0,5787037,27126735,27126736⟩ (by decide +kernel))
theorem uAOeb_cover:Covers 10 6 9 12 0 (3397/256) (107/8):=
  cover_leaf uAOeb uAOeb_ok68.1 uAOeb_ok68.2
theorem uDZc:Covers 10 6 9 12 0 (1685/128) (107/8):=join uAOea_cover uAOeb_cover
def uAOf:Plan:=⟨(107/8),(1725/128),2,10,10,6,9,12,0,94940573,14131187,896775058,10000000000,35243333367680,(4065590209013/541633998653227008),⟨0,0,0,0,27126736,5787037,27126736,482253⟩⟩
private theorem uBMy : Valid uAOf ∧ Priced uAOf :=
  ub9 uAOf (by decide +kernel) (ub8 uAOf ⟨0,0,5787037,27126735,27126736⟩ ⟨0,0,5787037,27126735,27126736⟩ (by decide +kernel))
theorem uDZe:Covers 10 6 9 12 0 (107/8) (1725/128):=
  cover_leaf uAOf uBMy.1 uBMy.2
def uAOg:Plan:=⟨(1725/128),(869/64),2,10,10,6,9,12,0,94727581,14237683,893484137,10000000000,35243333367680,(4062034307573/539646348924813312),⟨0,0,0,0,27126736,5787037,27126736,482253⟩⟩
private theorem uBMz : Valid uAOg ∧ Priced uAOg :=
  ub9 uAOg (by decide +kernel) (ub8 uAOg ⟨0,0,5787037,27126735,27126736⟩ ⟨0,0,5787037,27126735,27126736⟩ (by decide +kernel))
theorem uDZf:Covers 10 6 9 12 0 (1725/128) (869/64):=
  cover_leaf uAOg uBMz.1 uBMz.2
theorem uDZd:Covers 10 6 9 12 0 (107/8) (869/64):= (join uDZe uDZf)
def uAOh:Plan:=⟨(869/64),(3505/256),1,10,10,6,9,12,0,82690606,14356467,971953871,10000000000,26663333335104,(85104195365/20965731474604032),⟨2734375000,303819444,303819444,0,0,596064815,0,49672068⟩⟩
private theorem uBM0 : Valid uAOh ∧ Priced uAOh :=
  ub9 uAOh (by decide +kernel) (ub8 uAOh ⟨0,0,596064815,0,0⟩ ⟨303819444,0,596064815,0,0⟩ (by decide +kernel))
theorem uDZh:Covers 10 6 9 12 0 (869/64) (3505/256):=
  cover_leaf uAOh uBM0.1 uBM0.2
def uAOi:Plan:=⟨(3505/256),(1767/128),1,10,10,6,9,12,0,82571822,14475251,971953871,10000000000,26663333332800,(595358761475/146760120322228224),⟨0,0,0,0,0,596064815,0,49672068⟩⟩
private theorem uBM1 : Valid uAOi ∧ Priced uAOi :=
  ub9 uAOi (by decide +kernel) (ub8 uAOi ⟨0,0,596064815,0,0⟩ ⟨0,0,596064815,0,0⟩ (by decide +kernel))
theorem uDZi:Covers 10 6 9 12 0 (3505/256) (1767/128):=
  cover_leaf uAOi uBM1.1 uBM1.2
theorem uDZg:Covers 10 6 9 12 0 (869/64) (1767/128):= (join uDZh uDZi)
def uAOj:Plan:=⟨(1767/128),(1979/100),0,6,10,6,9,12,0,70891199,20751300,880558496,10000000000,18373333335040,(271100640219/118186560704217088),⟨0,0,0,0,0,1307870370,0,108989198⟩⟩
private theorem uBM2 : Valid uAOj ∧ Priced uAOj :=
  ub9 uAOj (by decide +kernel) (ub8 uAOj ⟨0,0,1307870370,0,0⟩ ⟨0,0,1307870370,0,0⟩ (by decide +kernel))
theorem uDZj:Covers 10 6 9 12 0 (1767/128) (1979/100):=
  cover_leaf uAOj uBM2.1 uBM2.2
theorem uBiz:Covers 10 6 9 12 0 (1203/100) (1979/100):= (join (join (join uDZV uDZW) (join uDZZ uDZa)) (join (join uDZb uDZc) (join uDZd (join uDZg uDZj))))
