import Q7Structure

set_option maxRecDepth 200000

namespace Support12Cert

open NumericalSemigroup


theorem d_min14_alpha_values :
    (certNS d_min14 d_min14_check).alpha 0 = 1 ∧
    (certNS d_min14 d_min14_check).alpha 1 = 0 ∧
    (certNS d_min14 d_min14_check).alpha 2 = 2 ∧
    (certNS d_min14 d_min14_check).alpha 3 = 0 ∧
    (certNS d_min14 d_min14_check).alpha 4 = 0 ∧
    (certNS d_min14 d_min14_check).alpha 5 = 3 ∧
    (certNS d_min14 d_min14_check).alpha 6 = 0 ∧
    (certNS d_min14 d_min14_check).alpha 7 = 4 := by

  have hinv := Check.sound d_min14 d_min14_check

  have h0 : (certNS d_min14 d_min14_check).alpha 0 = 1 :=
    N2Assembly.alpha_zero_NS _ (by have := NS.q_pos (certNS d_min14 d_min14_check); omega)

  refine ⟨h0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩

  · rw [hinv.alpha_eq 1 (by decide) (by decide)]; native_decide

  · rw [hinv.alpha_eq 2 (by decide) (by decide)]; native_decide

  · rw [hinv.alpha_eq 3 (by decide) (by decide)]; native_decide

  · rw [hinv.alpha_eq 4 (by decide) (by decide)]; native_decide

  · rw [hinv.alpha_eq 5 (by decide) (by decide)]; native_decide

  · rw [hinv.alpha_eq 6 (by decide) (by decide)]; native_decide

  · rw [show (certNS d_min14 d_min14_check).alpha 7 = alphaQComp d_min14.m d_min14.rho d_min14.q d_min14.A d_min14.P from hinv.alphaq_eq]; native_decide


theorem d_min14_W0_from_alpha :
    (certNS d_min14 d_min14_check).W0 = - (Nat.choose (2 + 1) 3 : ℤ) := by

  have ha := d_min14_alpha_values

  rcases ha with ⟨ha0,ha1,ha2,ha3,ha4,ha5,ha6,ha7⟩

  have hinv := Check.sound d_min14 d_min14_check

  have hn : (certNS d_min14 d_min14_check).Pleft.card = 3 := by

    rw [hinv.Pleft_eq]; native_decide

  have hq : (certNS d_min14 d_min14_check).q = 7 := hinv.q_eq

  have hrho : (certNS d_min14 d_min14_check).rho = 0 := hinv.rho_eq

  exact q7_support12_W0_from_alpha (certNS d_min14 d_min14_check) 2 hq hrho ha1 ha2 ha3 ha4 ha5 ha6 ha7 hn


theorem d_family_b2_alpha_values :
    (certNS d_family_b2 d_family_b2_check).alpha 0 = 1 ∧
    (certNS d_family_b2 d_family_b2_check).alpha 1 = 0 ∧
    (certNS d_family_b2 d_family_b2_check).alpha 2 = 2 ∧
    (certNS d_family_b2 d_family_b2_check).alpha 3 = 0 ∧
    (certNS d_family_b2 d_family_b2_check).alpha 4 = 0 ∧
    (certNS d_family_b2 d_family_b2_check).alpha 5 = 3 ∧
    (certNS d_family_b2 d_family_b2_check).alpha 6 = 0 ∧
    (certNS d_family_b2 d_family_b2_check).alpha 7 = 4 := by

  have hinv := Check.sound d_family_b2 d_family_b2_check

  have h0 : (certNS d_family_b2 d_family_b2_check).alpha 0 = 1 :=
    N2Assembly.alpha_zero_NS _ (by have := NS.q_pos (certNS d_family_b2 d_family_b2_check); omega)

  refine ⟨h0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩

  · rw [hinv.alpha_eq 1 (by decide) (by decide)]; native_decide

  · rw [hinv.alpha_eq 2 (by decide) (by decide)]; native_decide

  · rw [hinv.alpha_eq 3 (by decide) (by decide)]; native_decide

  · rw [hinv.alpha_eq 4 (by decide) (by decide)]; native_decide

  · rw [hinv.alpha_eq 5 (by decide) (by decide)]; native_decide

  · rw [hinv.alpha_eq 6 (by decide) (by decide)]; native_decide

  · rw [show (certNS d_family_b2 d_family_b2_check).alpha 7 = alphaQComp d_family_b2.m d_family_b2.rho d_family_b2.q d_family_b2.A d_family_b2.P from hinv.alphaq_eq]; native_decide


theorem d_family_b2_W0_from_alpha :
    (certNS d_family_b2 d_family_b2_check).W0 = - (Nat.choose (2 + 1) 3 : ℤ) := by

  have ha := d_family_b2_alpha_values

  rcases ha with ⟨ha0,ha1,ha2,ha3,ha4,ha5,ha6,ha7⟩

  have hinv := Check.sound d_family_b2 d_family_b2_check

  have hn : (certNS d_family_b2 d_family_b2_check).Pleft.card = 3 := by

    rw [hinv.Pleft_eq]; native_decide

  have hq : (certNS d_family_b2 d_family_b2_check).q = 7 := hinv.q_eq

  have hrho : (certNS d_family_b2 d_family_b2_check).rho = 0 := hinv.rho_eq

  exact q7_support12_W0_from_alpha (certNS d_family_b2 d_family_b2_check) 2 hq hrho ha1 ha2 ha3 ha4 ha5 ha6 ha7 hn


theorem d_family_b3_alpha_values :
    (certNS d_family_b3 d_family_b3_check).alpha 0 = 1 ∧
    (certNS d_family_b3 d_family_b3_check).alpha 1 = 0 ∧
    (certNS d_family_b3 d_family_b3_check).alpha 2 = 3 ∧
    (certNS d_family_b3 d_family_b3_check).alpha 3 = 0 ∧
    (certNS d_family_b3 d_family_b3_check).alpha 4 = 0 ∧
    (certNS d_family_b3 d_family_b3_check).alpha 5 = 6 ∧
    (certNS d_family_b3 d_family_b3_check).alpha 6 = 0 ∧
    (certNS d_family_b3 d_family_b3_check).alpha 7 = 10 := by

  have hinv := Check.sound d_family_b3 d_family_b3_check

  have h0 : (certNS d_family_b3 d_family_b3_check).alpha 0 = 1 :=
    N2Assembly.alpha_zero_NS _ (by have := NS.q_pos (certNS d_family_b3 d_family_b3_check); omega)

  refine ⟨h0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩

  · rw [hinv.alpha_eq 1 (by decide) (by decide)]; native_decide

  · rw [hinv.alpha_eq 2 (by decide) (by decide)]; native_decide

  · rw [hinv.alpha_eq 3 (by decide) (by decide)]; native_decide

  · rw [hinv.alpha_eq 4 (by decide) (by decide)]; native_decide

  · rw [hinv.alpha_eq 5 (by decide) (by decide)]; native_decide

  · rw [hinv.alpha_eq 6 (by decide) (by decide)]; native_decide

  · rw [show (certNS d_family_b3 d_family_b3_check).alpha 7 = alphaQComp d_family_b3.m d_family_b3.rho d_family_b3.q d_family_b3.A d_family_b3.P from hinv.alphaq_eq]; native_decide


theorem d_family_b3_W0_from_alpha :
    (certNS d_family_b3 d_family_b3_check).W0 = - (Nat.choose (3 + 1) 3 : ℤ) := by

  have ha := d_family_b3_alpha_values

  rcases ha with ⟨ha0,ha1,ha2,ha3,ha4,ha5,ha6,ha7⟩

  have hinv := Check.sound d_family_b3 d_family_b3_check

  have hn : (certNS d_family_b3 d_family_b3_check).Pleft.card = 4 := by

    rw [hinv.Pleft_eq]; native_decide

  have hq : (certNS d_family_b3 d_family_b3_check).q = 7 := hinv.q_eq

  have hrho : (certNS d_family_b3 d_family_b3_check).rho = 0 := hinv.rho_eq

  exact q7_support12_W0_from_alpha (certNS d_family_b3 d_family_b3_check) 3 hq hrho ha1 ha2 ha3 ha4 ha5 ha6 ha7 hn


theorem d_family_b4_alpha_values :
    (certNS d_family_b4 d_family_b4_check).alpha 0 = 1 ∧
    (certNS d_family_b4 d_family_b4_check).alpha 1 = 0 ∧
    (certNS d_family_b4 d_family_b4_check).alpha 2 = 4 ∧
    (certNS d_family_b4 d_family_b4_check).alpha 3 = 0 ∧
    (certNS d_family_b4 d_family_b4_check).alpha 4 = 0 ∧
    (certNS d_family_b4 d_family_b4_check).alpha 5 = 10 ∧
    (certNS d_family_b4 d_family_b4_check).alpha 6 = 0 ∧
    (certNS d_family_b4 d_family_b4_check).alpha 7 = 20 := by

  have hinv := Check.sound d_family_b4 d_family_b4_check

  have h0 : (certNS d_family_b4 d_family_b4_check).alpha 0 = 1 :=
    N2Assembly.alpha_zero_NS _ (by have := NS.q_pos (certNS d_family_b4 d_family_b4_check); omega)

  refine ⟨h0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩

  · rw [hinv.alpha_eq 1 (by decide) (by decide)]; native_decide

  · rw [hinv.alpha_eq 2 (by decide) (by decide)]; native_decide

  · rw [hinv.alpha_eq 3 (by decide) (by decide)]; native_decide

  · rw [hinv.alpha_eq 4 (by decide) (by decide)]; native_decide

  · rw [hinv.alpha_eq 5 (by decide) (by decide)]; native_decide

  · rw [hinv.alpha_eq 6 (by decide) (by decide)]; native_decide

  · rw [show (certNS d_family_b4 d_family_b4_check).alpha 7 = alphaQComp d_family_b4.m d_family_b4.rho d_family_b4.q d_family_b4.A d_family_b4.P from hinv.alphaq_eq]; native_decide


theorem d_family_b4_W0_from_alpha :
    (certNS d_family_b4 d_family_b4_check).W0 = - (Nat.choose (4 + 1) 3 : ℤ) := by

  have ha := d_family_b4_alpha_values

  rcases ha with ⟨ha0,ha1,ha2,ha3,ha4,ha5,ha6,ha7⟩

  have hinv := Check.sound d_family_b4 d_family_b4_check

  have hn : (certNS d_family_b4 d_family_b4_check).Pleft.card = 5 := by

    rw [hinv.Pleft_eq]; native_decide

  have hq : (certNS d_family_b4 d_family_b4_check).q = 7 := hinv.q_eq

  have hrho : (certNS d_family_b4 d_family_b4_check).rho = 0 := hinv.rho_eq

  exact q7_support12_W0_from_alpha (certNS d_family_b4 d_family_b4_check) 4 hq hrho ha1 ha2 ha3 ha4 ha5 ha6 ha7 hn


theorem d_family_b5_alpha_values :
    (certNS d_family_b5 d_family_b5_check).alpha 0 = 1 ∧
    (certNS d_family_b5 d_family_b5_check).alpha 1 = 0 ∧
    (certNS d_family_b5 d_family_b5_check).alpha 2 = 5 ∧
    (certNS d_family_b5 d_family_b5_check).alpha 3 = 0 ∧
    (certNS d_family_b5 d_family_b5_check).alpha 4 = 0 ∧
    (certNS d_family_b5 d_family_b5_check).alpha 5 = 15 ∧
    (certNS d_family_b5 d_family_b5_check).alpha 6 = 0 ∧
    (certNS d_family_b5 d_family_b5_check).alpha 7 = 35 := by

  have hinv := Check.sound d_family_b5 d_family_b5_check

  have h0 : (certNS d_family_b5 d_family_b5_check).alpha 0 = 1 :=
    N2Assembly.alpha_zero_NS _ (by have := NS.q_pos (certNS d_family_b5 d_family_b5_check); omega)

  refine ⟨h0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩

  · rw [hinv.alpha_eq 1 (by decide) (by decide)]; native_decide

  · rw [hinv.alpha_eq 2 (by decide) (by decide)]; native_decide

  · rw [hinv.alpha_eq 3 (by decide) (by decide)]; native_decide

  · rw [hinv.alpha_eq 4 (by decide) (by decide)]; native_decide

  · rw [hinv.alpha_eq 5 (by decide) (by decide)]; native_decide

  · rw [hinv.alpha_eq 6 (by decide) (by decide)]; native_decide

  · rw [show (certNS d_family_b5 d_family_b5_check).alpha 7 = alphaQComp d_family_b5.m d_family_b5.rho d_family_b5.q d_family_b5.A d_family_b5.P from hinv.alphaq_eq]; native_decide


theorem d_family_b5_W0_from_alpha :
    (certNS d_family_b5 d_family_b5_check).W0 = - (Nat.choose (5 + 1) 3 : ℤ) := by

  have ha := d_family_b5_alpha_values

  rcases ha with ⟨ha0,ha1,ha2,ha3,ha4,ha5,ha6,ha7⟩

  have hinv := Check.sound d_family_b5 d_family_b5_check

  have hn : (certNS d_family_b5 d_family_b5_check).Pleft.card = 6 := by

    rw [hinv.Pleft_eq]; native_decide

  have hq : (certNS d_family_b5 d_family_b5_check).q = 7 := hinv.q_eq

  have hrho : (certNS d_family_b5 d_family_b5_check).rho = 0 := hinv.rho_eq

  exact q7_support12_W0_from_alpha (certNS d_family_b5 d_family_b5_check) 5 hq hrho ha1 ha2 ha3 ha4 ha5 ha6 ha7 hn


end Support12Cert
