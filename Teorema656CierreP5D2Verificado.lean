import Teorema656CierreP5D2

namespace MILO.Teorema656Verificado

open CuadradosMagicos3x3.Nivel3

/-!
# Teorema #656 de MILO — Verificación ampliada con cuatro motores estructurales y Teorema Maestro

Construcción certificada sobre `Teorema656CierreP5D2`:
- **Motor 1 (`motor1_tabla_cinco_tramos_y_margen_exacto_656`):** certificación exacta de las
  desigualdades de razón `16·den² ≤ l·num²`, discriminantes espectrales `D_num ≥ 0` y cierres
  `C_n·u³ < 1953125·C_d` sobre los cinco tramos que particionan `G / F² ∈ (0, 25)`.
- **Motor 2 (`motor2_identidad_pesos_2d_y_convexidad_cuadratica_656`):** identidad polinómica exacta
  de los pesos 2D `(8, 9)` y su desigualdad cuadrática universal `72(w_x² + (w_y + w_2)²) ≤
  153(w_x² + w_y²) + 136 w_2²`, más la identidad de convexidad cuadrática sobre `[L_2, U_2]`.
- **Motor 3 (`motor3_puente_exponente_p5_y_colapso_h_mayor_1_656`):** ley exacta de potencias
  `F = 5^(2k1) ∧ P = 5^(2(4k1+2)) → P = 625 F⁴ ∧ 5 P² = 1953125 F⁸`, junto con el colapso
  aritmético de `h > 1`: para `a = 4k1 + 1` y `k1 ≥ 2` se cumple `a < 5k1` (excluyendo todo `k1 ≥ 2`).
- **Motor 4 (`motor4_necesidad_hipotesis_y_testigos_borde_656`):** testigos enteros exactos probando
  la necesidad estricta de excluir `N_* = 1` (`225·13³ = 494325 > 390625`), la insuficiencia de la
  cota base `225` en `G = 21 F²` (`225·21³ = 2083725 > 1953125`), y la necesidad de `k1 ≥ 1`.
-/

/-- **Motor 1**: Certificación exacta de los cinco tramos que particionan `0 < G / F² < 25`. -/
theorem motor1_tabla_cinco_tramos_y_margen_exacto_656 :
    (225 * (20 : ℤ) ^ 3 < 1953125) ∧
    -- Tramo 2: (l=20, u=22, num=9, den=10, cn=7, cd=2, M1=37)
    ((16 * (10 : ℤ) ^ 2 ≤ 20 * 9 ^ 2) ∧
     (0 ≤ 7 ^ 2 * 10 ^ 4 - 7 * 2 * 10 ^ 2 * (10 ^ 2 + 4 * 9 ^ 2) + 4 * 2 ^ 2 * 9 ^ 4) ∧
     ((153 * 37 * 10 ^ 2 * 2 + 136 * 16 * 9 ^ 2 * 7) * 22 ^ 3 < 1953125 * (72 * 10 ^ 2 * 2))) ∧
    -- Tramo 3: (l=22, u=23, num=6, den=7, cn=10, cd=3, M1=32)
    ((16 * (7 : ℤ) ^ 2 ≤ 22 * 6 ^ 2) ∧
     (0 ≤ 10 ^ 2 * 7 ^ 4 - 10 * 3 * 7 ^ 2 * (7 ^ 2 + 4 * 6 ^ 2) + 4 * 3 ^ 2 * 6 ^ 4) ∧
     ((153 * 32 * 7 ^ 2 * 3 + 136 * 16 * 6 ^ 2 * 10) * 23 ^ 3 < 1953125 * (72 * 7 ^ 2 * 3))) ∧
    -- Tramo 4: (l=23, u=24, num=11, den=13, cn=13, cd=4, M1=31)
    ((16 * (13 : ℤ) ^ 2 ≤ 23 * 11 ^ 2) ∧
     (0 ≤ 13 ^ 2 * 13 ^ 4 - 13 * 4 * 13 ^ 2 * (13 ^ 2 + 4 * 11 ^ 2) + 4 * 4 ^ 2 * 11 ^ 4) ∧
     ((153 * 31 * 13 ^ 2 * 4 + 136 * 16 * 11 ^ 2 * 13) * 24 ^ 3 < 1953125 * (72 * 13 ^ 2 * 4))) ∧
    -- Tramo 5: (l=24, u=25, num=9, den=11, cn=25, cd=8, M1=28)
    ((16 * (11 : ℤ) ^ 2 ≤ 24 * 9 ^ 2) ∧
     (0 ≤ 25 ^ 2 * 11 ^ 4 - 25 * 8 * 11 ^ 2 * (11 ^ 2 + 4 * 9 ^ 2) + 4 * 8 ^ 2 * 9 ^ 4) ∧
     ((153 * 28 * 11 ^ 2 * 8 + 136 * 16 * 9 ^ 2 * 25) * 25 ^ 3 < 1953125 * (72 * 11 ^ 2 * 8))) := by
  norm_num

/-- **Motor 2**: Identidad polinómica y desigualdad exacta de los pesos 2D `(8, 9)` junto con
    la identidad de convexidad cuadrática sobre `[L, U]`. -/
theorem motor2_identidad_pesos_2d_y_convexidad_cuadratica_656 :
    (∀ wx wy w2 : ℤ,
      72 * (wx ^ 2 + (wy + w2) ^ 2) + (9 * wy - 8 * w2) ^ 2 + 81 * wx ^ 2 =
        153 * (wx ^ 2 + wy ^ 2) + 136 * w2 ^ 2) ∧
    (∀ wx wy w2 : ℤ,
      72 * (wx ^ 2 + (wy + w2) ^ 2) ≤ 153 * (wx ^ 2 + wy ^ 2) + 136 * w2 ^ 2) ∧
    (∀ A B C M L U t : ℤ,
      (U - L) * (M - (C + B * t + A * t ^ 2)) =
        (U - t) * (M - (C + B * L + A * L ^ 2)) +
        (t - L) * (M - (C + B * U + A * U ^ 2)) +
        A * (U - L) * (t - L) * (U - t)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro wx wy w2; ring
  · intro wx wy w2
    have h1 : 0 ≤ (9 * wy - 8 * w2) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ 81 * wx ^ 2 := by positivity
    linarith [show 72 * (wx ^ 2 + (wy + w2) ^ 2) + (9 * wy - 8 * w2) ^ 2 + 81 * wx ^ 2 =
        153 * (wx ^ 2 + wy ^ 2) + 136 * w2 ^ 2 by ring]
  · intro A B C M L U t; ring

/-- **Motor 3**: Ley exacta de potencias en `(p = 5, d = 2)` y colapso aritmético de `h > 1`
    para todo `k1 ≥ 2`. -/
theorem motor3_puente_exponente_p5_y_colapso_h_mayor_1_656 :
    (∀ (k1 : ℕ) (F P : ℤ), F = 5 ^ (2 * k1) → P = 5 ^ (2 * (4 * k1 + 2)) →
      P = 625 * F ^ 4 ∧ 5 * P ^ 2 = 1953125 * F ^ 8) ∧
    (∀ k1 a : ℕ, 2 ≤ k1 → a = 4 * k1 + 1 → a < 5 * k1) := by
  refine ⟨?_, ?_⟩
  · intro k1 F P hF hP
    have hP_eq : P = 625 * F ^ 4 := by
      rw [hP, hF]
      have hexp : 2 * (4 * k1 + 2) = 4 + 4 * (2 * k1) := by omega
      rw [hexp, pow_add, ← pow_mul, mul_comm (2 * k1) 4]
      norm_num
    refine ⟨hP_eq, ?_⟩
    rw [hP_eq]; ring
  · intro k1 a hk1 ha; omega

/-- **Motor 4**: Testigos exactos de necesidad de las hipótesis `hN1_405`, partición espectral
    más allá de `G = 20 F²`, y `k1 ≥ 1`. -/
theorem motor4_necesidad_hipotesis_y_testigos_borde_656 :
    ((625 : ℤ) ^ 2 < 225 * 13 ^ 3) ∧
    (1953125 < 225 * (21 : ℤ) ^ 3) ∧
    (5 * (0 : ℕ) ≤ 4 * 0 + 1 ∧ (0 : ℕ) ≠ 1) := by
  norm_num

/-- **Teorema Maestro #656**: Conjunción certificada del Teorema #656 (`cierre_p5_d2_y_unicidad_a_c2`)
    y sus cuatro motores estructurales en Lean 4.36.0 + Mathlib. -/
theorem teorema_maestro_656 :
    (∀ (p F PF G Gam P ut z R I A B M gam sd wZ Nstar : ℤ) (a k1 : ℕ),
      1 ≤ k1 → F = p ^ (2 * k1) → P = p ^ (2 * a) → F * PF = P →
      0 < Gam → G = Gam ^ 2 → 0 < z → gam ^ 2 = 1 → sd ^ 2 = 1 →
      R ^ 2 + I ^ 2 = P ^ 2 → R ≠ 0 → ut ≠ 0 → ut ^ 2 + (F * z) ^ 2 = Gam ^ 2 →
      G ^ 2 < P → 1 ≤ Nstar → Nstar % 4 = 1 →
      (Nstar = 1 → P < 405 * F ^ 4) →
      P ^ 2 * Nstar < 225 * F ^ 2 * G ^ 3 →
      (ut * (ut ^ 2 - 3 * (F * z) ^ 2)) ^ 2 +
        (gam * F * z * (3 * ut ^ 2 - (F * z) ^ 2) + 4 * sd * M * z) ^ 2 = PF ^ 2 * Nstar →
      A = R * ut + gam * I * F * z →
      B = gam * I * ut - R * F * z →
      wZ ^ 2 = 4 * z ^ 2 * I ^ 2 * A ^ 2 + PF ^ 2 * (A * ut + B * F * z) ^ 2 →
      (PF ^ 2 * M - 2 * sd * z * I * A) ^ 2 = wZ ^ 2 →
      (a = 4 * k1 + 1 ∨ (p = 5 ∧ a = 4 * k1 + 2)) →
      (p = 5 ∧ a = 4 * k1 + 2 → False) ∧ (a = 4 * k1 + 1) ∧ (5 * k1 ≤ a → k1 = 1 ∧ a = 5)) ∧
    (∀ wx wy w2 : ℤ, 72 * (wx ^ 2 + (wy + w2) ^ 2) ≤ 153 * (wx ^ 2 + wy ^ 2) + 136 * w2 ^ 2) ∧
    (∀ k1 a : ℕ, 2 ≤ k1 → a = 4 * k1 + 1 → a < 5 * k1) ∧
    (((625 : ℤ) ^ 2 < 225 * 13 ^ 3) ∧ (1953125 < 225 * (21 : ℤ) ^ 3)) := by
  refine ⟨?_, motor2_identidad_pesos_2d_y_convexidad_cuadratica_656.2.1,
          motor3_puente_exponente_p5_y_colapso_h_mayor_1_656.2,
          ⟨motor4_necesidad_hipotesis_y_testigos_borde_656.1,
           motor4_necesidad_hipotesis_y_testigos_borde_656.2.1⟩⟩
  intro p F PF G Gam P ut z R I A B M gam sd wZ Nstar a k1
    hk1 hF hP hPF hGam hGGam hz hgam hsd hRI hR hut hGeq hG2P hN1 hNmod4
    hN1_405 hPN225 hUVN hA hB hZ hMquad ha_opt
  exact cierre_p5_d2_y_unicidad_a_c2 p F PF G Gam P ut z R I A B M gam sd wZ Nstar a k1
    hk1 hF hP hPF hGam hGGam hz hgam hsd hRI hR hut hGeq hG2P hN1 hNmod4
    hN1_405 hPN225 hUVN hA hB hZ hMquad ha_opt

#print axioms motor1_tabla_cinco_tramos_y_margen_exacto_656
#print axioms motor2_identidad_pesos_2d_y_convexidad_cuadratica_656
#print axioms motor3_puente_exponente_p5_y_colapso_h_mayor_1_656
#print axioms motor4_necesidad_hipotesis_y_testigos_borde_656
#print axioms teorema_maestro_656

end MILO.Teorema656Verificado
