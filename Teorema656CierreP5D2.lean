import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

namespace CuadradosMagicos3x3.Nivel3

/-!
# Teorema #656 de MILO (`cierre_p5_d2_y_unicidad_a_c2`)

Extracto autocontenido de `FORMAL_N3/AuditoriaSeccion8_20.lean` (Sección 8.20, líneas 28–727).
Cierre incondicional de `(p = 5, d = 2)` para todo `k1 ≥ 1` y `z ≥ 1`, unicidad absoluta
`a = 4 * k1 + 1`, y reducción `5 * k1 ≤ a → k1 = 1 ∧ a = 5` en el sector `c = 2` de `N₃`.
-/

/-- Lema auxiliar (Paso 2): cota de autovalor `c = cn / cd` sobre `W2abs = 4 * z * wZ`. -/
private lemma cota_W2_parametrica_c2
    (P F PF Gam ut z R I A B wZ num den cn cd : ℤ)
    (hP : 0 < P) (hF : 0 < F) (hGam : 0 < Gam) (hz : 0 < z)
    (hnum : 0 < num) (hden : 0 < den) (hnd : num < den)
    (hcd : 0 < cd) (hcn2 : 2 * cd ≤ cn)
    (hF2PF2 : F ^ 2 * PF ^ 2 = P ^ 2)
    (hRI : R ^ 2 + I ^ 2 = P ^ 2)
    (hR : R ≠ 0) (hut : ut ≠ 0)
    (hGeq : ut ^ 2 + (F * z) ^ 2 = Gam ^ 2)
    (hAB : A ^ 2 + B ^ 2 = P ^ 2 * Gam ^ 2)
    (hratio : den * (F * z) < num * Gam)
    (hDnum : 0 ≤ cn ^ 2 * den ^ 4 - cn * cd * den ^ 2 * (den ^ 2 + 4 * num ^ 2) + 4 * cd ^ 2 * num ^ 4)
    (hZ : wZ ^ 2 = 4 * z ^ 2 * I ^ 2 * A ^ 2 + PF ^ 2 * (A * ut + B * F * z) ^ 2) :
    den ^ 2 * cd * (F ^ 4 * (4 * z * wZ) ^ 2) < 16 * num ^ 2 * cn * P ^ 4 * Gam ^ 6 := by
  set qz := F * z
  set x := qz ^ 2
  set y := I ^ 2
  have hqz_pos : 0 < qz := mul_pos hF hz
  have hut_pos : 0 < ut ^ 2 := sq_pos_of_ne_zero hut
  have hcn_pos : 0 < cn := by linarith only [hcd, hcn2]
  have hx_pos : 0 < x := by positivity
  have hx_lt : x < Gam ^ 2 := by linarith only [hGeq, hut_pos]
  have hy_lt : y < P ^ 2 := by
    have hR2 : 0 < R ^ 2 := sq_pos_of_ne_zero hR
    linarith only [hRI, hR2]
  have hdx_lt : den ^ 2 * x < num ^ 2 * Gam ^ 2 := by
    have := mul_lt_mul'' hratio hratio (by positivity) (by positivity)
    have h1 : (den * (F * z)) * (den * (F * z)) = den ^ 2 * x := by dsimp only [x, qz]; ring
    have h2 : (num * Gam) * (num * Gam) = num ^ 2 * Gam ^ 2 := by ring
    linarith only [this, h1, h2]
  have hF4W2 : F ^ 4 * (4 * z * wZ) ^ 2 = 16 * x * (4 * x * y * A ^ 2 + P ^ 2 * (A * ut + B * qz) ^ 2) := by
    dsimp only [x, y, qz]
    calc
      F ^ 4 * (4 * z * wZ) ^ 2 = 16 * (F * z) ^ 2 * (F ^ 2 * wZ ^ 2) := by ring
      _ = 16 * (F * z) ^ 2 * (F ^ 2 * (4 * z ^ 2 * I ^ 2 * A ^ 2 + PF ^ 2 * (A * ut + B * F * z) ^ 2)) := by rw [hZ]
      _ = 16 * (F * z) ^ 2 * (4 * (F * z) ^ 2 * I ^ 2 * A ^ 2 + (F ^ 2 * PF ^ 2) * (A * ut + B * F * z) ^ 2) := by ring
      _ = 16 * (F * z) ^ 2 * (4 * (F * z) ^ 2 * I ^ 2 * A ^ 2 + P ^ 2 * (A * ut + B * (F * z)) ^ 2) := by rw [hF2PF2]; ring
  have hcGx_pos : 0 < cn * Gam ^ 2 - cd * x := by
    have h1 : cd * x < cd * Gam ^ 2 := mul_lt_mul_of_pos_left hx_lt hcd
    have h2 : cd * Gam ^ 2 < cn * Gam ^ 2 := mul_lt_mul_of_pos_right (by linarith only [hcd, hcn2]) (by positivity)
    linarith only [h1, h2]
  have hDint_nn : 0 ≤ cn ^ 2 * Gam ^ 4 - cn * cd * Gam ^ 2 * (Gam ^ 2 + 4 * x) + 4 * cd ^ 2 * x ^ 2 := by
    set Dint := cn ^ 2 * Gam ^ 4 - cn * cd * Gam ^ 2 * (Gam ^ 2 + 4 * x) + 4 * cd ^ 2 * x ^ 2
    set Dnum := cn ^ 2 * den ^ 4 - cn * cd * den ^ 2 * (den ^ 2 + 4 * num ^ 2) + 4 * cd ^ 2 * num ^ 4
    have hmon_id : den ^ 4 * Dint =
        Gam ^ 4 * Dnum +
        4 * cd * (num ^ 2 * Gam ^ 2 - den ^ 2 * x) *
          (cn * den ^ 2 * Gam ^ 2 - cd * (num ^ 2 * Gam ^ 2 + den ^ 2 * x)) := by
      dsimp only [Dint, Dnum]; ring
    have hnum2_lt : num ^ 2 < den ^ 2 := by
      have := mul_lt_mul'' hnd hnd (le_of_lt hnum) (le_of_lt hnum)
      have h1 : num * num = num ^ 2 := by ring
      have h2 : den * den = den ^ 2 := by ring
      linarith only [this, h1, h2]
    have hfac2_nn : 0 ≤ cn * den ^ 2 * Gam ^ 2 - cd * (num ^ 2 * Gam ^ 2 + den ^ 2 * x) := by
      have h1 : num ^ 2 * Gam ^ 2 < den ^ 2 * Gam ^ 2 := mul_lt_mul_of_pos_right hnum2_lt (by positivity)
      have h2 : den ^ 2 * x < den ^ 2 * Gam ^ 2 := mul_lt_mul_of_pos_left hx_lt (by positivity)
      have hsum : num ^ 2 * Gam ^ 2 + den ^ 2 * x < 2 * den ^ 2 * Gam ^ 2 := by linarith only [h1, h2]
      have h3 : cd * (num ^ 2 * Gam ^ 2 + den ^ 2 * x) < cd * (2 * den ^ 2 * Gam ^ 2) :=
        mul_lt_mul_of_pos_left hsum hcd
      have h4 : cd * (2 * den ^ 2 * Gam ^ 2) ≤ cn * den ^ 2 * Gam ^ 2 := by
        have := mul_le_mul_of_nonneg_right hcn2 (by positivity : (0 : ℤ) ≤ den ^ 2 * Gam ^ 2)
        have hrew : cd * (2 * den ^ 2 * Gam ^ 2) = (2 * cd) * (den ^ 2 * Gam ^ 2) := by ring
        have hrew2 : cn * den ^ 2 * Gam ^ 2 = cn * (den ^ 2 * Gam ^ 2) := by ring
        linarith only [this, hrew, hrew2]
      linarith only [h3, h4]
    have hterm_a : 0 ≤ Gam ^ 4 * Dnum := mul_nonneg (by positivity) hDnum
    have hterm_b : 0 ≤ 4 * cd * (num ^ 2 * Gam ^ 2 - den ^ 2 * x) *
        (cn * den ^ 2 * Gam ^ 2 - cd * (num ^ 2 * Gam ^ 2 + den ^ 2 * x)) := by
      have hgap : 0 < num ^ 2 * Gam ^ 2 - den ^ 2 * x := by linarith only [hdx_lt]
      positivity
    have hden4D : 0 ≤ den ^ 4 * Dint := by linarith only [hmon_id, hterm_a, hterm_b]
    exact nonneg_of_mul_nonneg_right hden4D (by positivity)
  have hquad_nn : 0 ≤ (cn * Gam ^ 2 - cd * x) *
      (cn * P ^ 2 * Gam ^ 2 * (A ^ 2 + B ^ 2) - cd * (4 * x * y * A ^ 2 + P ^ 2 * (A * ut + B * qz) ^ 2)) := by
    set C := cn * Gam ^ 2 - cd * x
    have hC_def : C = cn * Gam ^ 2 - cd * x := rfl
    have hC_D : C * (cn * Gam ^ 2 - cd * ut ^ 2 - 4 * cd * x) - cd ^ 2 * ut ^ 2 * x =
        cn ^ 2 * Gam ^ 4 - cn * cd * Gam ^ 2 * (Gam ^ 2 + 4 * x) + 4 * cd ^ 2 * x ^ 2 := by
      have hut2 : ut ^ 2 = Gam ^ 2 - x := by linarith only [hGeq]
      rw [hut2, hC_def]; ring
    have hid1 : C * (cn * P ^ 2 * Gam ^ 2 * (A ^ 2 + B ^ 2) - cd * (4 * x * y * A ^ 2 + P ^ 2 * (A * ut + B * qz) ^ 2)) =
        P ^ 2 * (C * B - cd * ut * qz * A) ^ 2 +
        (P ^ 2 * (C * (cn * Gam ^ 2 - cd * ut ^ 2 - 4 * cd * x) - cd ^ 2 * ut ^ 2 * x) +
          4 * cd * x * C * (P ^ 2 - y)) * A ^ 2 := by
      have hstepB : C * (cn * Gam ^ 2 - cd * qz ^ 2) = C ^ 2 := by
        dsimp only [C, x]; ring
      have h1 : C * (cn * P ^ 2 * Gam ^ 2 * (A ^ 2 + B ^ 2) - cd * (4 * x * y * A ^ 2 + P ^ 2 * (A * ut + B * qz) ^ 2)) -
          (P ^ 2 * (C * B - cd * ut * qz * A) ^ 2 +
            (P ^ 2 * (C * (cn * Gam ^ 2 - cd * ut ^ 2 - 4 * cd * x) - cd ^ 2 * ut ^ 2 * x) +
              4 * cd * x * C * (P ^ 2 - y)) * A ^ 2) =
          P ^ 2 * B ^ 2 * (C * (cn * Gam ^ 2 - cd * qz ^ 2) - C ^ 2) +
          P ^ 2 * A ^ 2 * cd ^ 2 * ut ^ 2 * (x - qz ^ 2) := by ring
      have hx_eq : x - qz ^ 2 = 0 := by dsimp only [x]; ring
      rw [hstepB, sub_self, hx_eq] at h1
      linarith only [h1]
    rw [hid1, hC_D]
    have h1 : 0 ≤ P ^ 2 * (C * B - cd * ut * qz * A) ^ 2 := by positivity
    have hc1 : 0 ≤ P ^ 2 * (cn ^ 2 * Gam ^ 4 - cn * cd * Gam ^ 2 * (Gam ^ 2 + 4 * x) + 4 * cd ^ 2 * x ^ 2) :=
      mul_nonneg (by positivity) hDint_nn
    have hc2 : 0 ≤ 4 * cd * x * C * (P ^ 2 - y) := by
      have : 0 < P ^ 2 - y := by linarith only [hy_lt]
      positivity
    have h2 : 0 ≤ (P ^ 2 * (cn ^ 2 * Gam ^ 4 - cn * cd * Gam ^ 2 * (Gam ^ 2 + 4 * x) + 4 * cd ^ 2 * x ^ 2) +
        4 * cd * x * C * (P ^ 2 - y)) * A ^ 2 := by
      have hc : 0 ≤ P ^ 2 * (cn ^ 2 * Gam ^ 4 - cn * cd * Gam ^ 2 * (Gam ^ 2 + 4 * x) + 4 * cd ^ 2 * x ^ 2) +
          4 * cd * x * C * (P ^ 2 - y) := by linarith only [hc1, hc2]
      positivity
    linarith only [h1, h2]
  have hinner : cd * (4 * x * y * A ^ 2 + P ^ 2 * (A * ut + B * qz) ^ 2) ≤ cn * P ^ 4 * Gam ^ 4 := by
    have h0 := nonneg_of_mul_nonneg_right hquad_nn hcGx_pos
    rw [hAB] at h0; linarith only [h0]
  have hstep1 : den ^ 2 * cd * (F ^ 4 * (4 * z * wZ) ^ 2) ≤ (16 * den ^ 2 * x) * (cn * P ^ 4 * Gam ^ 4) := by
    rw [hF4W2]
    have := mul_le_mul_of_nonneg_left hinner (by positivity : (0 : ℤ) ≤ 16 * den ^ 2 * x)
    have hrewL : den ^ 2 * cd * (16 * x * (4 * x * y * A ^ 2 + P ^ 2 * (A * ut + B * qz) ^ 2)) =
        (16 * den ^ 2 * x) * (cd * (4 * x * y * A ^ 2 + P ^ 2 * (A * ut + B * qz) ^ 2)) := by ring
    linarith only [this, hrewL]
  have hstep2 : (16 * den ^ 2 * x) * (cn * P ^ 4 * Gam ^ 4) < (16 * num ^ 2 * Gam ^ 2) * (cn * P ^ 4 * Gam ^ 4) := by
    have h16 : 16 * den ^ 2 * x < 16 * num ^ 2 * Gam ^ 2 := by linarith only [hdx_lt]
    exact mul_lt_mul_of_pos_right h16 (by positivity)
  have hrewR : (16 * num ^ 2 * Gam ^ 2) * (cn * P ^ 4 * Gam ^ 4) = 16 * num ^ 2 * cn * P ^ 4 * Gam ^ 6 := by ring
  linarith only [hstep1, hstep2, hrewR]

/-- 1. Lema paramétrico entero por autovalor `c = cn / cd` (con `2 * cd ≤ cn`, `0 < num < den`)
    y pesos 2D `(8, 9)` para `U0^2 + V0^2` en la arquitectura unificada de `c = 2`. -/
theorem cota_U0_V0_parametrica_c2
    (P F PF Gam ut z R I A B M gam sd wZ num den cn cd M1 : ℤ)
    (hP : 0 < P) (hF : 0 < F) (hGam : 0 < Gam) (hz : 0 < z)
    (hnum : 0 < num) (hden : 0 < den) (hnd : num < den)
    (hcd : 0 < cd) (hcn2 : 2 * cd ≤ cn)
    (hPF : F * PF = P)
    (hgam : gam ^ 2 = 1) (hsd : sd ^ 2 = 1)
    (hRI : R ^ 2 + I ^ 2 = P ^ 2)
    (hR : R ≠ 0) (hut : ut ≠ 0)
    (hGeq : ut ^ 2 + (F * z) ^ 2 = Gam ^ 2)
    (hratio : den * (F * z) < num * Gam)
    (hDnum : 0 ≤ cn ^ 2 * den ^ 4 - cn * cd * den ^ 2 * (den ^ 2 + 4 * num ^ 2) + 4 * cd ^ 2 * num ^ 4)
    (hfU : P ^ 4 * Gam ^ 6 +
        8 * P ^ 2 * (F * z) ^ 3 * (3 * Gam ^ 2 - 4 * (F * z) ^ 2) * (P ^ 2 * (Gam + F * z)) +
        16 * (F * z) ^ 4 * (P ^ 2 * (Gam + F * z)) ^ 2 < M1 * P ^ 4 * Gam ^ 6)
    (hfL : P ^ 4 * Gam ^ 6 +
        8 * P ^ 2 * (F * z) ^ 3 * (3 * Gam ^ 2 - 4 * (F * z) ^ 2) * (-P ^ 2 * (Gam - F * z)) +
        16 * (F * z) ^ 4 * (-P ^ 2 * (Gam - F * z)) ^ 2 < M1 * P ^ 4 * Gam ^ 6)
    (hA : A = R * ut + gam * I * F * z)
    (hB : B = gam * I * ut - R * F * z)
    (hZ : wZ ^ 2 = 4 * z ^ 2 * I ^ 2 * A ^ 2 + PF ^ 2 * (A * ut + B * F * z) ^ 2)
    (hMquad : (PF ^ 2 * M - 2 * sd * z * I * A) ^ 2 = wZ ^ 2) :
    72 * den ^ 2 * cd *
      ((ut * (ut ^ 2 - 3 * (F * z) ^ 2)) ^ 2 +
        (gam * F * z * (3 * ut ^ 2 - (F * z) ^ 2) + 4 * sd * M * z) ^ 2) <
      (153 * M1 * den ^ 2 * cd + 136 * 16 * num ^ 2 * cn) * Gam ^ 6 := by
  set qz := F * z
  set c3 := ut * (ut ^ 2 - 3 * qz ^ 2)
  set s3 := qz * (3 * ut ^ 2 - qz ^ 2)
  set U0 := c3
  set V0 := gam * s3 + 4 * sd * M * z
  have hF2PF2 : F ^ 2 * PF ^ 2 = P ^ 2 := by
    calc F ^ 2 * PF ^ 2 = (F * PF) ^ 2 := by ring
    _ = P ^ 2 := by rw [hPF]
  have hP4_pos : 0 < P ^ 4 := by positivity
  have hAB : A ^ 2 + B ^ 2 = P ^ 2 * Gam ^ 2 := by
    rw [hA, hB]
    calc
      (R * ut + gam * I * F * z) ^ 2 + (gam * I * ut - R * F * z) ^ 2
          = (R ^ 2 + gam ^ 2 * I ^ 2) * (ut ^ 2 + (F * z) ^ 2) := by ring
      _ = P ^ 2 * Gam ^ 2 := by rw [hgam, one_mul, hRI, hGeq]
  have hc3s3 : c3 ^ 2 + s3 ^ 2 = Gam ^ 6 := by
    dsimp only [c3, s3]
    calc
      (ut * (ut ^ 2 - 3 * qz ^ 2)) ^ 2 + (qz * (3 * ut ^ 2 - qz ^ 2)) ^ 2
          = (ut ^ 2 + qz ^ 2) ^ 3 := by ring
      _ = Gam ^ 6 := by rw [hGeq]; ring
  -- Paso 1: ‖W1‖^2 < M1 * (P/F)^4 * Gam^6 por convexidad cuadrática
  set W1x := PF ^ 2 * c3
  set W1y := PF ^ 2 * gam * s3 + 8 * z ^ 2 * I * A
  have hW1_bound : F ^ 4 * (W1x ^ 2 + W1y ^ 2) < M1 * P ^ 4 * Gam ^ 6 := by
    set Sz := gam * I * A
    have hSz_eq : 2 * Sz - P ^ 2 * qz = qz * (2 * I ^ 2 - P ^ 2) + (gam * ut) * (2 * R * I) := by
      dsimp only [Sz]; rw [hA]
      calc
        2 * (gam * I * (R * ut + gam * I * F * z)) - P ^ 2 * (F * z)
            = F * z * (2 * gam ^ 2 * I ^ 2 - P ^ 2) + gam * ut * (2 * R * I) := by ring
        _ = qz * (2 * I ^ 2 - P ^ 2) + (gam * ut) * (2 * R * I) := by rw [hgam]; dsimp only [qz]; ring
    have hSz_sq : (2 * Sz - P ^ 2 * qz) ^ 2 ≤ (Gam * P ^ 2) ^ 2 := by
      rw [hSz_eq]
      have hcs : (qz * (2 * I ^ 2 - P ^ 2) + (gam * ut) * (2 * R * I)) ^ 2 ≤
          (qz ^ 2 + (gam * ut) ^ 2) * ((2 * I ^ 2 - P ^ 2) ^ 2 + (2 * R * I) ^ 2) := by
        have hsq : 0 ≤ (qz * (2 * R * I) - (gam * ut) * (2 * I ^ 2 - P ^ 2)) ^ 2 := sq_nonneg _
        have hid : (qz ^ 2 + (gam * ut) ^ 2) * ((2 * I ^ 2 - P ^ 2) ^ 2 + (2 * R * I) ^ 2) -
            (qz * (2 * I ^ 2 - P ^ 2) + (gam * ut) * (2 * R * I)) ^ 2 =
            (qz * (2 * R * I) - (gam * ut) * (2 * I ^ 2 - P ^ 2)) ^ 2 := by ring
        linarith only [hsq, hid]
      have hleft : qz ^ 2 + (gam * ut) ^ 2 = Gam ^ 2 := by
        calc qz ^ 2 + (gam * ut) ^ 2 = gam ^ 2 * ut ^ 2 + qz ^ 2 := by ring
        _ = ut ^ 2 + qz ^ 2 := by rw [hgam, one_mul]
        _ = Gam ^ 2 := hGeq
      have hright : (2 * I ^ 2 - P ^ 2) ^ 2 + (2 * R * I) ^ 2 = P ^ 4 := by
        calc
          (2 * I ^ 2 - P ^ 2) ^ 2 + (2 * R * I) ^ 2 = (2 * I ^ 2 - (R ^ 2 + I ^ 2)) ^ 2 + (2 * R * I) ^ 2 := by rw [← hRI]
          _ = (R ^ 2 + I ^ 2) ^ 2 := by ring
          _ = P ^ 4 := by rw [hRI]; ring
      rw [hleft, hright] at hcs
      have heq : Gam ^ 2 * P ^ 4 = (Gam * P ^ 2) ^ 2 := by ring
      linarith only [hcs, heq]
    set L2 := -P ^ 2 * (Gam - qz)
    set U2 := P ^ 2 * (Gam + qz)
    have hbounds : L2 ≤ 2 * Sz ∧ 2 * Sz ≤ U2 := by
      have hGP : 0 ≤ Gam * P ^ 2 := by positivity
      have habs : -(Gam * P ^ 2) ≤ 2 * Sz - P ^ 2 * qz ∧ 2 * Sz - P ^ 2 * qz ≤ Gam * P ^ 2 := by
        have h1 : (Gam * P ^ 2 - (2 * Sz - P ^ 2 * qz)) * (Gam * P ^ 2 + (2 * Sz - P ^ 2 * qz)) ≥ 0 := by
          have hid : (Gam * P ^ 2 - (2 * Sz - P ^ 2 * qz)) * (Gam * P ^ 2 + (2 * Sz - P ^ 2 * qz)) =
              (Gam * P ^ 2) ^ 2 - (2 * Sz - P ^ 2 * qz) ^ 2 := by ring
          linarith only [hSz_sq, hid]
        constructor <;> by_contra hc
        · have ha : 2 * Sz - P ^ 2 * qz < -(Gam * P ^ 2) := lt_of_not_ge hc
          have : (Gam * P ^ 2 - (2 * Sz - P ^ 2 * qz)) * (Gam * P ^ 2 + (2 * Sz - P ^ 2 * qz)) < 0 :=
            mul_neg_of_pos_of_neg (by linarith only [hGP, ha]) (by linarith only [ha])
          linarith only [h1, this]
        · have hb : Gam * P ^ 2 < 2 * Sz - P ^ 2 * qz := lt_of_not_ge hc
          have : (Gam * P ^ 2 - (2 * Sz - P ^ 2 * qz)) * (Gam * P ^ 2 + (2 * Sz - P ^ 2 * qz)) < 0 :=
            mul_neg_of_neg_of_pos (by linarith only [hb]) (by linarith only [hGP, hb])
          linarith only [h1, this]
      constructor <;> dsimp only [L2, U2] <;> linarith only [habs.1, habs.2]
    set t := 2 * Sz
    have hW1_quad : F ^ 4 * (W1x ^ 2 + W1y ^ 2) =
        P ^ 4 * Gam ^ 6 + 8 * P ^ 2 * qz ^ 3 * (3 * Gam ^ 2 - 4 * qz ^ 2) * t + 16 * qz ^ 4 * t ^ 2 := by
      have hF2W1x : F ^ 2 * W1x = P ^ 2 * c3 := by
        dsimp only [W1x]; calc F ^ 2 * (PF ^ 2 * c3) = (F ^ 2 * PF ^ 2) * c3 := by ring
        _ = P ^ 2 * c3 := by rw [hF2PF2]
      have hF2W1y : F ^ 2 * gam * W1y = P ^ 2 * s3 + 4 * qz ^ 2 * t := by
        dsimp only [W1y, t, Sz, qz]
        calc
          F ^ 2 * gam * (PF ^ 2 * gam * s3 + 8 * z ^ 2 * I * A)
              = (F ^ 2 * PF ^ 2) * gam ^ 2 * s3 + 4 * (F * z) ^ 2 * (2 * (gam * I * A)) := by ring
          _ = P ^ 2 * s3 + 4 * (F * z) ^ 2 * (2 * (gam * I * A)) := by rw [hF2PF2, hgam]; ring
      have hs3_eq : s3 = qz * (3 * Gam ^ 2 - 4 * qz ^ 2) := by
        have hut2 : ut ^ 2 = Gam ^ 2 - qz ^ 2 := by linarith only [hGeq]
        dsimp only [s3]; rw [hut2]; ring
      calc
        F ^ 4 * (W1x ^ 2 + W1y ^ 2) = (F ^ 2 * W1x) ^ 2 + gam ^ 2 * (F ^ 2 * W1y) ^ 2 := by rw [hgam]; ring
        _ = (F ^ 2 * W1x) ^ 2 + (F ^ 2 * gam * W1y) ^ 2 := by ring
        _ = (P ^ 2 * c3) ^ 2 + (P ^ 2 * s3 + 4 * qz ^ 2 * t) ^ 2 := by rw [hF2W1x, hF2W1y]
        _ = P ^ 4 * (c3 ^ 2 + s3 ^ 2) + 8 * P ^ 2 * qz ^ 2 * s3 * t + 16 * qz ^ 4 * t ^ 2 := by ring
        _ = P ^ 4 * Gam ^ 6 + 8 * P ^ 2 * qz ^ 3 * (3 * Gam ^ 2 - 4 * qz ^ 2) * t + 16 * qz ^ 4 * t ^ 2 := by
          rw [hc3s3, hs3_eq]; ring
    set Bcoef := 8 * P ^ 2 * qz ^ 3 * (3 * Gam ^ 2 - 4 * qz ^ 2)
    set Acoef := 16 * qz ^ 4
    set fU := P ^ 4 * Gam ^ 6 + Bcoef * U2 + Acoef * U2 ^ 2
    set fL := P ^ 4 * Gam ^ 6 + Bcoef * L2 + Acoef * L2 ^ 2
    have hU_lt : fU < M1 * P ^ 4 * Gam ^ 6 := hfU
    have hL_lt : fL < M1 * P ^ 4 * Gam ^ 6 := hfL
    have hUL_pos : 0 < U2 - L2 := by
      dsimp only [U2, L2]
      have hrew : P ^ 2 * (Gam + qz) - -P ^ 2 * (Gam - qz) = 2 * P ^ 2 * Gam := by ring
      rw [hrew]; positivity
    have hconv : (U2 - L2) * (M1 * P ^ 4 * Gam ^ 6 - F ^ 4 * (W1x ^ 2 + W1y ^ 2)) =
        (U2 - t) * (M1 * P ^ 4 * Gam ^ 6 - fL) +
        (t - L2) * (M1 * P ^ 4 * Gam ^ 6 - fU) +
        Acoef * (U2 - L2) * (t - L2) * (U2 - t) := by
      rw [hW1_quad]; dsimp only [fL, fU, Bcoef, Acoef]; ring
    have hterm1 : 0 ≤ (U2 - t) * (M1 * P ^ 4 * Gam ^ 6 - fL) :=
      mul_nonneg (by linarith only [hbounds.2]) (le_of_lt (by linarith only [hL_lt]))
    have hterm2 : 0 ≤ (t - L2) * (M1 * P ^ 4 * Gam ^ 6 - fU) :=
      mul_nonneg (by linarith only [hbounds.1]) (le_of_lt (by linarith only [hU_lt]))
    have hterm3 : 0 ≤ Acoef * (U2 - L2) * (t - L2) * (U2 - t) := by
      have hA : 0 ≤ Acoef := by dsimp only [Acoef]; positivity
      have h1 : 0 ≤ t - L2 := by linarith only [hbounds.1]
      have h2 : 0 ≤ U2 - t := by linarith only [hbounds.2]
      positivity
    have hsum_pos : 0 < (U2 - t) * (M1 * P ^ 4 * Gam ^ 6 - fL) + (t - L2) * (M1 * P ^ 4 * Gam ^ 6 - fU) := by
      by_cases hcase : L2 < t
      · have hp : 0 < (t - L2) * (M1 * P ^ 4 * Gam ^ 6 - fU) :=
          mul_pos (by linarith only [hcase]) (by linarith only [hU_lt])
        linarith only [hterm1, hp]
      · have hteq : t = L2 := by linarith only [hbounds.1, hcase]
        have hp : 0 < (U2 - t) * (M1 * P ^ 4 * Gam ^ 6 - fL) :=
          mul_pos (by linarith only [hUL_pos, hteq]) (by linarith only [hL_lt])
        linarith only [hp, hterm2]
    have hprod_pos : 0 < (U2 - L2) * (M1 * P ^ 4 * Gam ^ 6 - F ^ 4 * (W1x ^ 2 + W1y ^ 2)) := by
      linarith only [hconv, hsum_pos, hterm3]
    have hdiff_pos := pos_of_mul_pos_right hprod_pos (le_of_lt hUL_pos)
    linarith only [hdiff_pos]
  -- Paso 2: den^2 * cd * F^4 * W2^2 < 16 * num^2 * cn * P^4 * Gam^6 vía autovalor c = cn / cd
  set W2abs := 4 * z * wZ
  have hW2_bound : den ^ 2 * cd * (F ^ 4 * W2abs ^ 2) < 16 * num ^ 2 * cn * P ^ 4 * Gam ^ 6 :=
    cota_W2_parametrica_c2 P F PF Gam ut z R I A B wZ num den cn cd
      hP hF hGam hz hnum hden hnd hcd hcn2 hF2PF2 hRI hR hut hGeq hAB hratio hDnum hZ
  -- Paso 3: Combinación 2D con pesos (8, 9)
  have hMpm : PF ^ 2 * M - 2 * sd * z * I * A = wZ ∨ PF ^ 2 * M - 2 * sd * z * I * A = -wZ :=
    sq_eq_sq_iff_eq_or_eq_neg.mp hMquad
  have hrel : ∃ W2 : ℤ, W2 ^ 2 = W2abs ^ 2 ∧ PF ^ 2 * V0 = W1y + W2 := by
    rcases hMpm with hplus | hminus
    · refine ⟨4 * sd * z * wZ, ?_, ?_⟩
      · calc (4 * sd * z * wZ) ^ 2 = sd ^ 2 * (4 * z * wZ) ^ 2 := by ring
        _ = W2abs ^ 2 := by rw [hsd]; dsimp only [W2abs]; ring
      · have hMval : PF ^ 2 * M = 2 * sd * z * I * A + wZ := by linarith only [hplus]
        dsimp only [V0, W1y]
        calc
          PF ^ 2 * (gam * s3 + 4 * sd * M * z) = PF ^ 2 * gam * s3 + 4 * sd * (PF ^ 2 * M) * z := by ring
          _ = PF ^ 2 * gam * s3 + 4 * sd * (2 * sd * z * I * A + wZ) * z := by rw [hMval]
          _ = PF ^ 2 * gam * s3 + 8 * sd ^ 2 * z ^ 2 * I * A + 4 * sd * z * wZ := by ring
          _ = PF ^ 2 * gam * s3 + 8 * z ^ 2 * I * A + 4 * sd * z * wZ := by rw [hsd]; ring
    · refine ⟨-(4 * sd * z * wZ), ?_, ?_⟩
      · calc (-(4 * sd * z * wZ)) ^ 2 = sd ^ 2 * (4 * z * wZ) ^ 2 := by ring
        _ = W2abs ^ 2 := by rw [hsd]; dsimp only [W2abs]; ring
      · have hMval : PF ^ 2 * M = 2 * sd * z * I * A - wZ := by linarith only [hminus]
        dsimp only [V0, W1y]
        calc
          PF ^ 2 * (gam * s3 + 4 * sd * M * z) = PF ^ 2 * gam * s3 + 4 * sd * (PF ^ 2 * M) * z := by ring
          _ = PF ^ 2 * gam * s3 + 4 * sd * (2 * sd * z * I * A - wZ) * z := by rw [hMval]
          _ = PF ^ 2 * gam * s3 + 8 * sd ^ 2 * z ^ 2 * I * A - 4 * sd * z * wZ := by ring
          _ = PF ^ 2 * gam * s3 + 8 * z ^ 2 * I * A + -(4 * sd * z * wZ) := by rw [hsd]; ring
  rcases hrel with ⟨W2, hW2sq, hPFV0⟩
  have hW1_scaled : den ^ 2 * cd * (F ^ 4 * (W1x ^ 2 + W1y ^ 2)) < M1 * den ^ 2 * cd * P ^ 4 * Gam ^ 6 := by
    have := mul_lt_mul_of_pos_left hW1_bound (by positivity : (0 : ℤ) < den ^ 2 * cd)
    have hrewR : den ^ 2 * cd * (M1 * P ^ 4 * Gam ^ 6) = M1 * den ^ 2 * cd * P ^ 4 * Gam ^ 6 := by ring
    linarith only [this, hrewR]
  have hcomb : 72 * den ^ 2 * cd * (F ^ 4 * (W1x ^ 2 + (W1y + W2) ^ 2)) <
      (153 * M1 * den ^ 2 * cd + 136 * 16 * num ^ 2 * cn) * P ^ 4 * Gam ^ 6 := by
    have hsq1 : 0 ≤ den ^ 2 * cd * F ^ 4 * (9 * W1y - 8 * W2) ^ 2 := by positivity
    have hsq2 : 0 ≤ 81 * den ^ 2 * cd * F ^ 4 * W1x ^ 2 := by positivity
    have hid : 72 * den ^ 2 * cd * (F ^ 4 * (W1x ^ 2 + (W1y + W2) ^ 2)) =
        153 * (den ^ 2 * cd * (F ^ 4 * (W1x ^ 2 + W1y ^ 2))) +
        136 * (den ^ 2 * cd * (F ^ 4 * W2 ^ 2)) -
        den ^ 2 * cd * F ^ 4 * (9 * W1y - 8 * W2) ^ 2 -
        81 * den ^ 2 * cd * F ^ 4 * W1x ^ 2 := by ring
    rw [hW2sq] at hid
    linarith only [hid, hsq1, hsq2, hW1_scaled, hW2_bound]
  have hrewL : 72 * den ^ 2 * cd * (F ^ 4 * (W1x ^ 2 + (W1y + W2) ^ 2)) =
      P ^ 4 * (72 * den ^ 2 * cd * (U0 ^ 2 + V0 ^ 2)) := by
    have hU : PF ^ 2 * U0 = W1x := rfl
    calc
      72 * den ^ 2 * cd * (F ^ 4 * (W1x ^ 2 + (W1y + W2) ^ 2))
          = 72 * den ^ 2 * cd * (F ^ 4 * ((PF ^ 2 * U0) ^ 2 + (PF ^ 2 * V0) ^ 2)) := by rw [← hU, ← hPFV0]
      _ = (F ^ 2 * PF ^ 2) ^ 2 * (72 * den ^ 2 * cd * (U0 ^ 2 + V0 ^ 2)) := by ring
      _ = P ^ 4 * (72 * den ^ 2 * cd * (U0 ^ 2 + V0 ^ 2)) := by rw [hF2PF2]; ring
  rw [hrewL] at hcomb
  have hrewR : (153 * M1 * den ^ 2 * cd + 136 * 16 * num ^ 2 * cn) * P ^ 4 * Gam ^ 6 =
      P ^ 4 * ((153 * M1 * den ^ 2 * cd + 136 * 16 * num ^ 2 * cn) * Gam ^ 6) := by ring
  rw [hrewR] at hcomb
  have hfin := lt_of_mul_lt_mul_left hcomb (le_of_lt hP4_pos)
  have hgoal : (ut * (ut ^ 2 - 3 * (F * z) ^ 2)) ^ 2 +
      (gam * F * z * (3 * ut ^ 2 - (F * z) ^ 2) + 4 * sd * M * z) ^ 2 = U0 ^ 2 + V0 ^ 2 := by
    dsimp only [U0, V0, c3, s3, qz]; ring
  linarith only [hfin, hgoal]

private lemma tramo_poly_bound
    (P Gam qz num M1 : ℤ)
    (hnum : 0 < num)
    (hU_pos : 0 < num ^ 6 * (M1 * P ^ 4 * Gam ^ 6 - (P ^ 4 * Gam ^ 6 +
        8 * P ^ 2 * qz ^ 3 * (3 * Gam ^ 2 - 4 * qz ^ 2) * (P ^ 2 * (Gam + qz)) +
        16 * qz ^ 4 * (P ^ 2 * (Gam + qz)) ^ 2)))
    (hL_pos : 0 < num ^ 6 * (M1 * P ^ 4 * Gam ^ 6 - (P ^ 4 * Gam ^ 6 +
        8 * P ^ 2 * qz ^ 3 * (3 * Gam ^ 2 - 4 * qz ^ 2) * (-P ^ 2 * (Gam - qz)) +
        16 * qz ^ 4 * (-P ^ 2 * (Gam - qz)) ^ 2))) :
    (P ^ 4 * Gam ^ 6 + 8 * P ^ 2 * qz ^ 3 * (3 * Gam ^ 2 - 4 * qz ^ 2) * (P ^ 2 * (Gam + qz)) +
        16 * qz ^ 4 * (P ^ 2 * (Gam + qz)) ^ 2 < M1 * P ^ 4 * Gam ^ 6) ∧
    (P ^ 4 * Gam ^ 6 + 8 * P ^ 2 * qz ^ 3 * (3 * Gam ^ 2 - 4 * qz ^ 2) * (-P ^ 2 * (Gam - qz)) +
        16 * qz ^ 4 * (-P ^ 2 * (Gam - qz)) ^ 2 < M1 * P ^ 4 * Gam ^ 6) := by
  have hnum6 : 0 < num ^ 6 := by positivity
  exact ⟨by linarith only [pos_of_mul_pos_right hU_pos (le_of_lt hnum6)],
         by linarith only [pos_of_mul_pos_right hL_pos (le_of_lt hnum6)]⟩

private lemma tramo2_endpoints (P Gam qz : ℤ) (hP : 0 < P) (hqz : 0 < qz)
    (hrat : 10 * qz < 9 * Gam) :
    (P ^ 4 * Gam ^ 6 + 8 * P ^ 2 * qz ^ 3 * (3 * Gam ^ 2 - 4 * qz ^ 2) * (P ^ 2 * (Gam + qz)) +
        16 * qz ^ 4 * (P ^ 2 * (Gam + qz)) ^ 2 < 37 * P ^ 4 * Gam ^ 6) ∧
    (P ^ 4 * Gam ^ 6 + 8 * P ^ 2 * qz ^ 3 * (3 * Gam ^ 2 - 4 * qz ^ 2) * (-P ^ 2 * (Gam - qz)) +
        16 * qz ^ 4 * (-P ^ 2 * (Gam - qz)) ^ 2 < 37 * P ^ 4 * Gam ^ 6) := by
  set w := 9 * Gam - 10 * qz
  have hw : 0 < w := by dsimp only [w]; linarith only [hrat]
  have h9G : 9 * Gam = 10 * qz + w := by dsimp only [w]; ring
  refine tramo_poly_bound P Gam qz 9 37 (by norm_num) ?_ ?_
  · have hid : 9 ^ 6 * (37 * P ^ 4 * Gam ^ 6 - (P ^ 4 * Gam ^ 6 +
        8 * P ^ 2 * qz ^ 3 * (3 * Gam ^ 2 - 4 * qz ^ 2) * (P ^ 2 * (Gam + qz)) +
        16 * qz ^ 4 * (P ^ 2 * (Gam + qz)) ^ 2)) =
        P ^ 4 * (763056 * qz ^ 6 + 11102400 * qz ^ 5 * w + 4612680 * qz ^ 4 * w ^ 2 +
          702504 * qz ^ 3 * w ^ 3 + 54000 * qz ^ 2 * w ^ 4 + 2160 * qz * w ^ 5 + 36 * w ^ 6) := by
      have hrew : 9 ^ 6 * (37 * P ^ 4 * Gam ^ 6 - (P ^ 4 * Gam ^ 6 +
          8 * P ^ 2 * qz ^ 3 * (3 * Gam ^ 2 - 4 * qz ^ 2) * (P ^ 2 * (Gam + qz)) +
          16 * qz ^ 4 * (P ^ 2 * (Gam + qz)) ^ 2)) =
          P ^ 4 * (36 * (9 * Gam) ^ 6 - 8 * 9 ^ 3 * qz ^ 3 * (3 * (9 * Gam) ^ 2 - 4 * 81 * qz ^ 2) * (9 * Gam + 9 * qz) -
            16 * 9 ^ 4 * qz ^ 4 * (9 * Gam + 9 * qz) ^ 2) := by ring
      rw [hrew, h9G]; ring
    rw [hid]; positivity
  · have hid : 9 ^ 6 * (37 * P ^ 4 * Gam ^ 6 - (P ^ 4 * Gam ^ 6 +
        8 * P ^ 2 * qz ^ 3 * (3 * Gam ^ 2 - 4 * qz ^ 2) * (-P ^ 2 * (Gam - qz)) +
        16 * qz ^ 4 * (-P ^ 2 * (Gam - qz)) ^ 2)) =
        P ^ 4 * (35755056 * qz ^ 6 + 21600000 * qz ^ 5 * w + 5662440 * qz ^ 4 * w ^ 2 +
          737496 * qz ^ 3 * w ^ 3 + 54000 * qz ^ 2 * w ^ 4 + 2160 * qz * w ^ 5 + 36 * w ^ 6) := by
      have hrew : 9 ^ 6 * (37 * P ^ 4 * Gam ^ 6 - (P ^ 4 * Gam ^ 6 +
          8 * P ^ 2 * qz ^ 3 * (3 * Gam ^ 2 - 4 * qz ^ 2) * (-P ^ 2 * (Gam - qz)) +
          16 * qz ^ 4 * (-P ^ 2 * (Gam - qz)) ^ 2)) =
          P ^ 4 * (36 * (9 * Gam) ^ 6 + 8 * 9 ^ 3 * qz ^ 3 * (3 * (9 * Gam) ^ 2 - 4 * 81 * qz ^ 2) * (9 * Gam - 9 * qz) -
            16 * 9 ^ 4 * qz ^ 4 * (9 * Gam - 9 * qz) ^ 2) := by ring
      rw [hrew, h9G]; ring
    rw [hid]; positivity

private lemma tramo3_endpoints (P Gam qz : ℤ) (hP : 0 < P) (hqz : 0 < qz)
    (hrat : 7 * qz < 6 * Gam) :
    (P ^ 4 * Gam ^ 6 + 8 * P ^ 2 * qz ^ 3 * (3 * Gam ^ 2 - 4 * qz ^ 2) * (P ^ 2 * (Gam + qz)) +
        16 * qz ^ 4 * (P ^ 2 * (Gam + qz)) ^ 2 < 32 * P ^ 4 * Gam ^ 6) ∧
    (P ^ 4 * Gam ^ 6 + 8 * P ^ 2 * qz ^ 3 * (3 * Gam ^ 2 - 4 * qz ^ 2) * (-P ^ 2 * (Gam - qz)) +
        16 * qz ^ 4 * (-P ^ 2 * (Gam - qz)) ^ 2 < 32 * P ^ 4 * Gam ^ 6) := by
  set w := 6 * Gam - 7 * qz
  have hw : 0 < w := by dsimp only [w]; linarith only [hrat]
  have h6G : 6 * Gam = 7 * qz + w := by dsimp only [w]; ring
  refine tramo_poly_bound P Gam qz 6 32 (by norm_num) ?_ ?_
  · have hid : 6 ^ 6 * (32 * P ^ 4 * Gam ^ 6 - (P ^ 4 * Gam ^ 6 +
        8 * P ^ 2 * qz ^ 3 * (3 * Gam ^ 2 - 4 * qz ^ 2) * (P ^ 2 * (Gam + qz)) +
        16 * qz ^ 4 * (P ^ 2 * (Gam + qz)) ^ 2)) =
        P ^ 4 * (75343 * qz ^ 6 + 1638294 * qz ^ 5 * w + 955761 * qz ^ 4 * w ^ 2 +
          207476 * qz ^ 3 * w ^ 3 + 22785 * qz ^ 2 * w ^ 4 + 1302 * qz * w ^ 5 + 31 * w ^ 6) := by
      have hrew : 6 ^ 6 * (32 * P ^ 4 * Gam ^ 6 - (P ^ 4 * Gam ^ 6 +
          8 * P ^ 2 * qz ^ 3 * (3 * Gam ^ 2 - 4 * qz ^ 2) * (P ^ 2 * (Gam + qz)) +
          16 * qz ^ 4 * (P ^ 2 * (Gam + qz)) ^ 2)) =
          P ^ 4 * (31 * (6 * Gam) ^ 6 - 8 * 6 ^ 3 * qz ^ 3 * (3 * (6 * Gam) ^ 2 - 4 * 36 * qz ^ 2) * (6 * Gam + 6 * qz) -
            16 * 6 ^ 4 * qz ^ 4 * (6 * Gam + 6 * qz) ^ 2) := by ring
      rw [hrew, h6G]; ring
    rw [hid]; positivity
  · have hid : 6 ^ 6 * (32 * P ^ 4 * Gam ^ 6 - (P ^ 4 * Gam ^ 6 +
        8 * P ^ 2 * qz ^ 3 * (3 * Gam ^ 2 - 4 * qz ^ 2) * (-P ^ 2 * (Gam - qz)) +
        16 * qz ^ 4 * (-P ^ 2 * (Gam - qz)) ^ 2)) =
        P ^ 4 * (3631567 * qz ^ 6 + 3162390 * qz ^ 5 * w + 1173489 * qz ^ 4 * w ^ 2 +
          217844 * qz ^ 3 * w ^ 3 + 22785 * qz ^ 2 * w ^ 4 + 1302 * qz * w ^ 5 + 31 * w ^ 6) := by
      have hrew : 6 ^ 6 * (32 * P ^ 4 * Gam ^ 6 - (P ^ 4 * Gam ^ 6 +
          8 * P ^ 2 * qz ^ 3 * (3 * Gam ^ 2 - 4 * qz ^ 2) * (-P ^ 2 * (Gam - qz)) +
          16 * qz ^ 4 * (-P ^ 2 * (Gam - qz)) ^ 2)) =
          P ^ 4 * (31 * (6 * Gam) ^ 6 + 8 * 6 ^ 3 * qz ^ 3 * (3 * (6 * Gam) ^ 2 - 4 * 36 * qz ^ 2) * (6 * Gam - 6 * qz) -
            16 * 6 ^ 4 * qz ^ 4 * (6 * Gam - 6 * qz) ^ 2) := by ring
      rw [hrew, h6G]; ring
    rw [hid]; positivity

private lemma tramo4_endpoints (P Gam qz : ℤ) (hP : 0 < P) (hqz : 0 < qz)
    (hrat : 13 * qz < 11 * Gam) :
    (P ^ 4 * Gam ^ 6 + 8 * P ^ 2 * qz ^ 3 * (3 * Gam ^ 2 - 4 * qz ^ 2) * (P ^ 2 * (Gam + qz)) +
        16 * qz ^ 4 * (P ^ 2 * (Gam + qz)) ^ 2 < 31 * P ^ 4 * Gam ^ 6) ∧
    (P ^ 4 * Gam ^ 6 + 8 * P ^ 2 * qz ^ 3 * (3 * Gam ^ 2 - 4 * qz ^ 2) * (-P ^ 2 * (Gam - qz)) +
        16 * qz ^ 4 * (-P ^ 2 * (Gam - qz)) ^ 2 < 31 * P ^ 4 * Gam ^ 6) := by
  set w := 11 * Gam - 13 * qz
  have hw : 0 < w := by dsimp only [w]; linarith only [hrat]
  have h11G : 11 * Gam = 13 * qz + w := by dsimp only [w]; ring
  refine tramo_poly_bound P Gam qz 11 31 (by norm_num) ?_ ?_
  · have hid : 11 ^ 6 * (31 * P ^ 4 * Gam ^ 6 - (P ^ 4 * Gam ^ 6 +
        8 * P ^ 2 * qz ^ 3 * (3 * Gam ^ 2 - 4 * qz ^ 2) * (P ^ 2 * (Gam + qz)) +
        16 * qz ^ 4 * (P ^ 2 * (Gam + qz)) ^ 2)) =
        P ^ 4 * (3995118 * qz ^ 6 + 35410492 * qz ^ 5 * w + 11020994 * qz ^ 4 * w ^ 2 +
          1286256 * qz ^ 3 * w ^ 3 + 76050 * qz ^ 2 * w ^ 4 + 2340 * qz * w ^ 5 + 30 * w ^ 6) := by
      have hrew : 11 ^ 6 * (31 * P ^ 4 * Gam ^ 6 - (P ^ 4 * Gam ^ 6 +
          8 * P ^ 2 * qz ^ 3 * (3 * Gam ^ 2 - 4 * qz ^ 2) * (P ^ 2 * (Gam + qz)) +
          16 * qz ^ 4 * (P ^ 2 * (Gam + qz)) ^ 2)) =
          P ^ 4 * (30 * (11 * Gam) ^ 6 - 8 * 11 ^ 3 * qz ^ 3 * (3 * (11 * Gam) ^ 2 - 4 * 121 * qz ^ 2) * (11 * Gam + 11 * qz) -
            16 * 11 ^ 4 * qz ^ 4 * (11 * Gam + 11 * qz) ^ 2) := by ring
      rw [hrew, h11G]; ring
    rw [hid]; positivity
  · have hid : 11 ^ 6 * (31 * P ^ 4 * Gam ^ 6 - (P ^ 4 * Gam ^ 6 +
        8 * P ^ 2 * qz ^ 3 * (3 * Gam ^ 2 - 4 * qz ^ 2) * (-P ^ 2 * (Gam - qz)) +
        16 * qz ^ 4 * (-P ^ 2 * (Gam - qz)) ^ 2)) =
        P ^ 4 * (144357054 * qz ^ 6 + 67801708 * qz ^ 5 * w + 13512626 * qz ^ 4 * w ^ 2 +
          1350144 * qz ^ 3 * w ^ 3 + 76050 * qz ^ 2 * w ^ 4 + 2340 * qz * w ^ 5 + 30 * w ^ 6) := by
      have hrew : 11 ^ 6 * (31 * P ^ 4 * Gam ^ 6 - (P ^ 4 * Gam ^ 6 +
          8 * P ^ 2 * qz ^ 3 * (3 * Gam ^ 2 - 4 * qz ^ 2) * (-P ^ 2 * (Gam - qz)) +
          16 * qz ^ 4 * (-P ^ 2 * (Gam - qz)) ^ 2)) =
          P ^ 4 * (30 * (11 * Gam) ^ 6 + 8 * 11 ^ 3 * qz ^ 3 * (3 * (11 * Gam) ^ 2 - 4 * 121 * qz ^ 2) * (11 * Gam - 11 * qz) -
            16 * 11 ^ 4 * qz ^ 4 * (11 * Gam - 11 * qz) ^ 2) := by ring
      rw [hrew, h11G]; ring
    rw [hid]; positivity

private lemma tramo5_endpoints (P Gam qz : ℤ) (hP : 0 < P) (hqz : 0 < qz)
    (hrat : 11 * qz < 9 * Gam) :
    (P ^ 4 * Gam ^ 6 + 8 * P ^ 2 * qz ^ 3 * (3 * Gam ^ 2 - 4 * qz ^ 2) * (P ^ 2 * (Gam + qz)) +
        16 * qz ^ 4 * (P ^ 2 * (Gam + qz)) ^ 2 < 28 * P ^ 4 * Gam ^ 6) ∧
    (P ^ 4 * Gam ^ 6 + 8 * P ^ 2 * qz ^ 3 * (3 * Gam ^ 2 - 4 * qz ^ 2) * (-P ^ 2 * (Gam - qz)) +
        16 * qz ^ 4 * (-P ^ 2 * (Gam - qz)) ^ 2 < 28 * P ^ 4 * Gam ^ 6) := by
  set w := 9 * Gam - 11 * qz
  have hw : 0 < w := by dsimp only [w]; linarith only [hrat]
  have h9G : 9 * Gam = 11 * qz + w := by dsimp only [w]; ring
  refine tramo_poly_bound P Gam qz 9 28 (by norm_num) ?_ ?_
  · have hid : 9 ^ 6 * (28 * P ^ 4 * Gam ^ 6 - (P ^ 4 * Gam ^ 6 +
        8 * P ^ 2 * qz ^ 3 * (3 * Gam ^ 2 - 4 * qz ^ 2) * (P ^ 2 * (Gam + qz)) +
        16 * qz ^ 4 * (P ^ 2 * (Gam + qz)) ^ 2)) =
        P ^ 4 * (1292787 * qz ^ 6 + 13965534 * qz ^ 5 * w + 5089797 * qz ^ 4 * w ^ 2 +
          701244 * qz ^ 3 * w ^ 3 + 49005 * qz ^ 2 * w ^ 4 + 1782 * qz * w ^ 5 + 27 * w ^ 6) := by
      have hrew : 9 ^ 6 * (28 * P ^ 4 * Gam ^ 6 - (P ^ 4 * Gam ^ 6 +
          8 * P ^ 2 * qz ^ 3 * (3 * Gam ^ 2 - 4 * qz ^ 2) * (P ^ 2 * (Gam + qz)) +
          16 * qz ^ 4 * (P ^ 2 * (Gam + qz)) ^ 2)) =
          P ^ 4 * (27 * (9 * Gam) ^ 6 - 8 * 9 ^ 3 * qz ^ 3 * (3 * (9 * Gam) ^ 2 - 4 * 81 * qz ^ 2) * (9 * Gam + 9 * qz) -
            16 * 9 ^ 4 * qz ^ 4 * (9 * Gam + 9 * qz) ^ 2) := by ring
      rw [hrew, h9G]; ring
    rw [hid]; positivity
  · have hid : 9 ^ 6 * (28 * P ^ 4 * Gam ^ 6 - (P ^ 4 * Gam ^ 6 +
        8 * P ^ 2 * qz ^ 3 * (3 * Gam ^ 2 - 4 * qz ^ 2) * (-P ^ 2 * (Gam - qz)) +
        16 * qz ^ 4 * (-P ^ 2 * (Gam - qz)) ^ 2)) =
        P ^ 4 * (47867139 * qz ^ 6 + 26667630 * qz ^ 5 * w + 6244533 * qz ^ 4 * w ^ 2 +
          736236 * qz ^ 3 * w ^ 3 + 49005 * qz ^ 2 * w ^ 4 + 1782 * qz * w ^ 5 + 27 * w ^ 6) := by
      have hrew : 9 ^ 6 * (28 * P ^ 4 * Gam ^ 6 - (P ^ 4 * Gam ^ 6 +
          8 * P ^ 2 * qz ^ 3 * (3 * Gam ^ 2 - 4 * qz ^ 2) * (-P ^ 2 * (Gam - qz)) +
          16 * qz ^ 4 * (-P ^ 2 * (Gam - qz)) ^ 2)) =
          P ^ 4 * (27 * (9 * Gam) ^ 6 + 8 * 9 ^ 3 * qz ^ 3 * (3 * (9 * Gam) ^ 2 - 4 * 81 * qz ^ 2) * (9 * Gam - 9 * qz) -
            16 * 9 ^ 4 * qz ^ 4 * (9 * Gam - 9 * qz) ^ 2) := by ring
      rw [hrew, h9G]; ring
    rw [hid]; positivity

/-- 2. CIERRE INCONDICIONAL DE (p = 5, d = 2) para todo `k1 ≥ 1` y `z ≥ 1`, unicidad absoluta
    `a = 4 * k1 + 1`, y reducción `h > 1 ⇒ (k1 = 1 ∧ a = 5)`. -/
theorem cierre_p5_d2_y_unicidad_a_c2
    (p F PF G Gam P ut z R I A B M gam sd wZ Nstar : ℤ) (a k1 : ℕ)
    (hk1 : 1 ≤ k1)
    (hF : F = p ^ (2 * k1))
    (hP : P = p ^ (2 * a))
    (hPF : F * PF = P)
    (hGam : 0 < Gam) (hGGam : G = Gam ^ 2)
    (hz : 0 < z)
    (hgam : gam ^ 2 = 1) (hsd : sd ^ 2 = 1)
    (hRI : R ^ 2 + I ^ 2 = P ^ 2)
    (hR : R ≠ 0) (hut : ut ≠ 0)
    (hGeq : ut ^ 2 + (F * z) ^ 2 = Gam ^ 2)
    (hG2P : G ^ 2 < P)
    (hN1 : 1 ≤ Nstar) (hNmod4 : Nstar % 4 = 1)
    (hN1_405 : Nstar = 1 → P < 405 * F ^ 4)
    (hPN225 : P ^ 2 * Nstar < 225 * F ^ 2 * G ^ 3)
    (hUVN : (ut * (ut ^ 2 - 3 * (F * z) ^ 2)) ^ 2 +
        (gam * F * z * (3 * ut ^ 2 - (F * z) ^ 2) + 4 * sd * M * z) ^ 2 = PF ^ 2 * Nstar)
    (hA : A = R * ut + gam * I * F * z)
    (hB : B = gam * I * ut - R * F * z)
    (hZ : wZ ^ 2 = 4 * z ^ 2 * I ^ 2 * A ^ 2 + PF ^ 2 * (A * ut + B * F * z) ^ 2)
    (hMquad : (PF ^ 2 * M - 2 * sd * z * I * A) ^ 2 = wZ ^ 2)
    (ha_opt : a = 4 * k1 + 1 ∨ (p = 5 ∧ a = 4 * k1 + 2)) :
    (p = 5 ∧ a = 4 * k1 + 2 → False) ∧
    (a = 4 * k1 + 1) ∧
    (5 * k1 ≤ a → k1 = 1 ∧ a = 5) := by
  have h_no_p5d2 : p = 5 ∧ a = 4 * k1 + 2 → False := by
    rintro ⟨hp5, ha2⟩
    have hF_pos : 0 < F := by rw [hF, hp5]; positivity
    have hP_pos : 0 < P := by rw [hP, hp5]; positivity
    have hG_pos : 0 < G := by rw [hGGam]; positivity
    have hF2PF2 : F ^ 2 * PF ^ 2 = P ^ 2 := by
      calc F ^ 2 * PF ^ 2 = (F * PF) ^ 2 := by ring
      _ = P ^ 2 := by rw [hPF]
    have hP_eq : P = 625 * F ^ 4 := by
      rw [hP, hF, hp5, ha2]
      have hexp : 2 * (4 * k1 + 2) = 4 + 4 * (2 * k1) := by omega
      rw [hexp, pow_add, ← pow_mul, mul_comm (2 * k1) 4]
      norm_num
    have hN5 : 5 ≤ Nstar := by
      by_cases h1 : Nstar = 1
      · have hlt := hN1_405 h1
        rw [hP_eq] at hlt
        have hF4 : 0 < F ^ 4 := by positivity
        linarith only [hlt, hF4]
      · omega
    have hG_lt25 : G < 25 * F ^ 2 := by
      by_contra hnot
      have hge : 25 * F ^ 2 ≤ G := le_of_not_gt hnot
      have hsq : 625 * F ^ 4 ≤ G ^ 2 := by
        have := mul_le_mul hge hge (by positivity) (le_of_lt hG_pos)
        have h1 : (25 * F ^ 2) * (25 * F ^ 2) = 625 * F ^ 4 := by ring
        have h2 : G * G = G ^ 2 := by ring
        linarith only [this, h1, h2]
      rw [hP_eq] at hG2P
      linarith only [hsq, hG2P]
    -- Luego z ≤ 4 (pues (F*z)^2 < Gam^2 = G < 25*F^2)
    have hz_le4 : z ≤ 4 := by
      have hFz2 : (F * z) ^ 2 < 25 * F ^ 2 := by
        have hut_pos : 0 < ut ^ 2 := sq_pos_of_ne_zero hut
        linarith only [hGeq, hGGam, hG_lt25, hut_pos]
      by_contra hnot
      have h5 : 5 ≤ z := by omega
      have h5F : 5 * F ≤ F * z := by
        have := mul_le_mul_of_nonneg_left h5 (le_of_lt hF_pos)
        linarith only [this]
      have hsq : 25 * F ^ 2 ≤ (F * z) ^ 2 := by
        have := mul_le_mul h5F h5F (by positivity) (by positivity)
        have h1 : (5 * F) * (5 * F) = 25 * F ^ 2 := by ring
        have h2 : (F * z) * (F * z) = (F * z) ^ 2 := by ring
        linarith only [this, h1, h2]
      linarith only [hFz2, hsq]
    have hL_base : 1953125 * F ^ 8 ≤ P ^ 2 * Nstar := by
      have := mul_le_mul_of_nonneg_left hN5 (by positivity : (0 : ℤ) ≤ P ^ 2)
      have hrew : P ^ 2 * 5 = 1953125 * F ^ 8 := by rw [hP_eq]; ring
      linarith only [this, hrew]
    -- Helper: de G ≤ u*F^2 y C_d * (U0^2 + V0^2) < C_n * Gam^6 y C_n * u^3 < 1953125 * C_d ⇒ False
    have hclose : ∀ (u Cd Cn : ℤ), 0 < Cd → G ≤ u * F ^ 2 →
        Cd * ((ut * (ut ^ 2 - 3 * (F * z) ^ 2)) ^ 2 +
          (gam * F * z * (3 * ut ^ 2 - (F * z) ^ 2) + 4 * sd * M * z) ^ 2) < Cn * Gam ^ 6 →
        Cn * u ^ 3 < 1953125 * Cd → False := by
      intro u Cd Cn hCd hGu hUV hcmp
      rw [hUVN] at hUV
      have hF2UV : Cd * (P ^ 2 * Nstar) < Cn * F ^ 2 * G ^ 3 := by
        have hmul := mul_lt_mul_of_pos_left hUV (by positivity : (0 : ℤ) < F ^ 2)
        have hrewL : F ^ 2 * (Cd * (PF ^ 2 * Nstar)) = Cd * ((F ^ 2 * PF ^ 2) * Nstar) := by ring
        have hrewR : F ^ 2 * (Cn * Gam ^ 6) = Cn * F ^ 2 * (Gam ^ 2) ^ 3 := by ring
        rw [hrewL, hF2PF2, hrewR, ← hGGam] at hmul
        exact hmul
      have hG3 : G ^ 3 ≤ (u * F ^ 2) ^ 3 := pow_le_pow_left₀ (le_of_lt hG_pos) hGu 3
      have hCn_pos : 0 < Cn := by
        have hposL : 0 < Cd * (P ^ 2 * Nstar) := by positivity
        have hposG : 0 < F ^ 2 * G ^ 3 := by positivity
        have : 0 < Cn * (F ^ 2 * G ^ 3) := by linarith only [hposL, hF2UV]
        exact pos_of_mul_pos_left this (le_of_lt hposG)
      have hR : Cn * F ^ 2 * G ^ 3 ≤ Cn * u ^ 3 * F ^ 8 := by
        have := mul_le_mul_of_nonneg_left hG3 (by positivity : (0 : ℤ) ≤ Cn * F ^ 2)
        have hrew : Cn * F ^ 2 * (u * F ^ 2) ^ 3 = Cn * u ^ 3 * F ^ 8 := by ring
        linarith only [this, hrew]
      have hL : 1953125 * Cd * F ^ 8 ≤ Cd * (P ^ 2 * Nstar) := by
        have := mul_le_mul_of_nonneg_left hL_base (le_of_lt hCd)
        have hrew : Cd * (1953125 * F ^ 8) = 1953125 * Cd * F ^ 8 := by ring
        linarith only [this, hrew]
      have hcmpF : Cn * u ^ 3 * F ^ 8 < 1953125 * Cd * F ^ 8 :=
        mul_lt_mul_of_pos_right hcmp (by positivity)
      linarith only [hL, hF2UV, hR, hcmpF]
    -- Helper: de l*F^2 < G y 16*den^2 ≤ l*num^2 y z ≤ 4 ⇒ den*(F*z) < num*Gam
    have hratio_of : ∀ (l num den : ℤ), 0 < num → 0 < den →
        l * F ^ 2 < G → 16 * den ^ 2 ≤ l * num ^ 2 → den * (F * z) < num * Gam := by
      intro l num den hnum hden hGl h16
      have hFz4 : F * z ≤ 4 * F := by
        have := mul_le_mul_of_nonneg_left hz_le4 (le_of_lt hF_pos)
        linarith only [this]
      have hsq : (den * (F * z)) ^ 2 < (num * Gam) ^ 2 := by
        have h1 : den * (F * z) ≤ 4 * den * F := by
          have := mul_le_mul_of_nonneg_left hFz4 (le_of_lt hden)
          linarith only [this]
        have h2 : (den * (F * z)) ^ 2 ≤ 16 * den ^ 2 * F ^ 2 := by
          have := mul_le_mul h1 h1 (by positivity) (by positivity)
          have hL : (den * (F * z)) * (den * (F * z)) = (den * (F * z)) ^ 2 := by ring
          have hR : (4 * den * F) * (4 * den * F) = 16 * den ^ 2 * F ^ 2 := by ring
          linarith only [this, hL, hR]
        have h3 : 16 * den ^ 2 * F ^ 2 ≤ l * num ^ 2 * F ^ 2 :=
          mul_le_mul_of_nonneg_right h16 (by positivity)
        have h4 : num ^ 2 * (l * F ^ 2) < num ^ 2 * G := mul_lt_mul_of_pos_left hGl (by positivity)
        have hR1 : num ^ 2 * (l * F ^ 2) = l * num ^ 2 * F ^ 2 := by ring
        have hR2 : num ^ 2 * G = (num * Gam) ^ 2 := by rw [hGGam]; ring
        linarith only [h2, h3, h4, hR1, hR2]
      by_contra hnot
      have hge : num * Gam ≤ den * (F * z) := le_of_not_gt hnot
      have : (num * Gam) ^ 2 ≤ (den * (F * z)) ^ 2 := by
        have := mul_le_mul hge hge (by positivity) (by positivity)
        have h1 : (num * Gam) * (num * Gam) = (num * Gam) ^ 2 := by ring
        have h2 : (den * (F * z)) * (den * (F * z)) = (den * (F * z)) ^ 2 := by ring
        linarith only [this, h1, h2]
      linarith only [hsq, this]
    -- Tramo 1: G ≤ 20 * F^2
    by_cases hG20 : G ≤ 20 * F ^ 2
    · have hG3 : G ^ 3 ≤ (20 * F ^ 2) ^ 3 := pow_le_pow_left₀ (le_of_lt hG_pos) hG20 3
      have hR : 225 * F ^ 2 * G ^ 3 ≤ 1800000 * F ^ 8 := by
        have := mul_le_mul_of_nonneg_left hG3 (by positivity : (0 : ℤ) ≤ 225 * F ^ 2)
        have hrew : 225 * F ^ 2 * (20 * F ^ 2) ^ 3 = 1800000 * F ^ 8 := by ring
        linarith only [this, hrew]
      have hF8 : 0 < F ^ 8 := by positivity
      linarith only [hL_base, hPN225, hR, hF8]
    have hGt20 : 20 * F ^ 2 < G := lt_of_not_ge hG20
    set qz := F * z
    have hqz_pos : 0 < qz := mul_pos hF_pos hz
    -- Tramo 2: 20*F^2 < G ≤ 22*F^2 (num/den = 9/10, c = 7/2, M1 = 37)
    by_cases hG22 : G ≤ 22 * F ^ 2
    · have hrat := hratio_of 20 9 10 (by norm_num) (by norm_num) hGt20 (by norm_num)
      obtain ⟨hfU, hfL⟩ := tramo2_endpoints P Gam qz hP_pos hqz_pos hrat
      have hbound := cota_U0_V0_parametrica_c2 P F PF Gam ut z R I A B M gam sd wZ 9 10 7 2 37
        hP_pos hF_pos hGam hz (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hPF hgam hsd hRI hR hut hGeq hrat (by norm_num) hfU hfL hA hB hZ hMquad
      exact hclose 22 (72 * 10 ^ 2 * 2) (153 * 37 * 10 ^ 2 * 2 + 136 * 16 * 9 ^ 2 * 7)
        (by norm_num) hG22 hbound (by norm_num)
    have hGt22 : 22 * F ^ 2 < G := lt_of_not_ge hG22
    -- Tramo 3: 22*F^2 < G ≤ 23*F^2 (num/den = 6/7, c = 10/3, M1 = 32)
    by_cases hG23 : G ≤ 23 * F ^ 2
    · have hrat := hratio_of 22 6 7 (by norm_num) (by norm_num) hGt22 (by norm_num)
      obtain ⟨hfU, hfL⟩ := tramo3_endpoints P Gam qz hP_pos hqz_pos hrat
      have hbound := cota_U0_V0_parametrica_c2 P F PF Gam ut z R I A B M gam sd wZ 6 7 10 3 32
        hP_pos hF_pos hGam hz (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hPF hgam hsd hRI hR hut hGeq hrat (by norm_num) hfU hfL hA hB hZ hMquad
      exact hclose 23 (72 * 7 ^ 2 * 3) (153 * 32 * 7 ^ 2 * 3 + 136 * 16 * 6 ^ 2 * 10)
        (by norm_num) hG23 hbound (by norm_num)
    have hGt23 : 23 * F ^ 2 < G := lt_of_not_ge hG23
    -- Tramo 4: 23*F^2 < G ≤ 24*F^2 (num/den = 11/13, c = 13/4, M1 = 31)
    by_cases hG24 : G ≤ 24 * F ^ 2
    · have hrat := hratio_of 23 11 13 (by norm_num) (by norm_num) hGt23 (by norm_num)
      obtain ⟨hfU, hfL⟩ := tramo4_endpoints P Gam qz hP_pos hqz_pos hrat
      have hbound := cota_U0_V0_parametrica_c2 P F PF Gam ut z R I A B M gam sd wZ 11 13 13 4 31
        hP_pos hF_pos hGam hz (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hPF hgam hsd hRI hR hut hGeq hrat (by norm_num) hfU hfL hA hB hZ hMquad
      exact hclose 24 (72 * 13 ^ 2 * 4) (153 * 31 * 13 ^ 2 * 4 + 136 * 16 * 11 ^ 2 * 13)
        (by norm_num) hG24 hbound (by norm_num)
    -- Tramo 5: 24*F^2 < G < 25*F^2 (num/den = 9/11, c = 25/8, M1 = 28)
    have hGt24 : 24 * F ^ 2 < G := lt_of_not_ge hG24
    have hrat := hratio_of 24 9 11 (by norm_num) (by norm_num) hGt24 (by norm_num)
    obtain ⟨hfU, hfL⟩ := tramo5_endpoints P Gam qz hP_pos hqz_pos hrat
    have hbound := cota_U0_V0_parametrica_c2 P F PF Gam ut z R I A B M gam sd wZ 9 11 25 8 28
      hP_pos hF_pos hGam hz (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hPF hgam hsd hRI hR hut hGeq hrat (by norm_num) hfU hfL hA hB hZ hMquad
    exact hclose 25 (72 * 11 ^ 2 * 8) (153 * 28 * 11 ^ 2 * 8 + 136 * 16 * 9 ^ 2 * 25)
      (by norm_num) (le_of_lt hG_lt25) hbound (by norm_num)
  have ha_eq : a = 4 * k1 + 1 := by
    rcases ha_opt with h1 | h2
    · exact h1
    · exact False.elim (h_no_p5d2 h2)
  refine ⟨h_no_p5d2, ha_eq, ?_⟩
  intro h5k
  omega

#print axioms cierre_p5_d2_y_unicidad_a_c2

end CuadradosMagicos3x3.Nivel3
