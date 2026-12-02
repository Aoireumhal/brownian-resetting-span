import ResetSpan.Blaschke

noncomputable section
open Complex Metric Set Filter
namespace ResetSpan

/-- Removing one real Blaschke zero keeps double zeros at the other
prescribed points, and leaves a zero at the point removed if it was double. -/
private theorem remove_disk_zero {f : ℂ→ℂ} {t M : ℝ} (ht : 0<t ∧ t<1)
    (hf : Differentiable ℂ f) (bounded : ∀ z : ℂ, ‖z‖=1 → ‖f z‖≤M)
    (root : f (-(t:ℂ))=0) :
    ∃ g : ℂ→ℂ, Differentiable ℂ g ∧ (∀z : ℂ, ‖z‖=1 → ‖g z‖≤M) ∧
      ‖f 0‖=t*‖g 0‖ ∧ (deriv f (-(t:ℂ))=0 → g (-(t:ℂ))=0) ∧
      ∀u : ℝ, u≠t → f (-(u:ℂ))=0 → deriv f (-(u:ℂ))=0 →
        g (-(u:ℂ))=0 ∧ deriv g (-(u:ℂ))=0 := by
  let g := fun z : ℂ => (1+(t:ℂ)*z)*dslope f (-(t:ℂ)) z
  have dg : Differentiable ℂ g := fun z =>
    (show Differentiable ℂ (fun z : ℂ => 1+(t:ℂ)*z) by fun_prop) z |>.mul
      ((hf.analyticAt z).dslope (-(t:ℂ))).differentiableAt
  have formula (z : ℂ) (ne : z≠-(t:ℂ)) :
      g z=f z*((1+(t:ℂ)*z)/(z+(t:ℂ))) := by
    simp only [g,dslope_of_ne f ne,slope_def_field,root,sub_zero,sub_neg_eq_add]
    ring
  refine ⟨g,dg,?_,?_,?_,?_⟩
  · intro z hz
    have ne : z≠-(t:ℂ) := by
      rintro rfl
      simp [abs_of_pos ht.1] at hz
      linarith only [ht.2,hz]
    have den : z+(t:ℂ)≠0 := by intro eq;apply ne;linear_combination eq
    have nrm : ‖1+(t:ℂ)*z‖=‖z+(t:ℂ)‖ := by
      have circ : z.re*z.re+z.im*z.im=1 := by
        simpa [←Complex.sq_norm,hz] using (Complex.normSq_apply z).symm
      have sq : ‖1+(t:ℂ)*z‖^2=‖z+(t:ℂ)‖^2 := by
        simp [Complex.sq_norm,Complex.normSq_apply]
        nlinarith [congrArg (fun y : ℝ => t^2*y) circ]
      nlinarith [norm_nonneg (1+(t:ℂ)*z),norm_nonneg (z+(t:ℂ))]
    simpa only [formula z ne,norm_mul,norm_div,nrm,div_self (norm_ne_zero_iff.mpr den),mul_one] using bounded z hz
  · have ne : (0:ℂ)≠-(t:ℂ) := by simpa using ht.1.ne'
    rw [formula 0 ne]
    simp [norm_mul,norm_div,abs_of_pos ht.1,ht.1.ne']
    field_simp [ht.1.ne']
  · intro d
    simp only [g,dslope_same,d,mul_zero]
  · intro u ut zero double
    let a : ℂ := -(u:ℂ)
    have ne : a≠-(t:ℂ) := fun eq=>ut (Complex.ofReal_injective (neg_injective eq))
    have den : a+(t:ℂ)≠0 := by intro eq;apply ne;linear_combination eq
    let h := fun z : ℂ => (1+(t:ℂ)*z)/(z+(t:ℂ))
    have hd : DifferentiableAt ℂ h a := by dsimp [h];fun_prop (disch:=assumption)
    have same : g =ᶠ[nhds a] (fun z=>f z*h z) := (eventually_ne_nhds ne).mono (fun _ hx=>formula _ hx)
    have d : HasDerivAt f 0 a := by simpa only [a,double] using (hf a).hasDerivAt
    have prod := d.mul hd.hasDerivAt
    refine ⟨by rw [formula _ ne,zero,zero_mul],?_⟩
    have hder := same.deriv_eq
    rw [hder]
    change deriv (f*h) a=0
    rw [prod.deriv]
    simp [a,zero]

theorem double_disk_product :
    ∀ xs : List ℝ, xs.Nodup → (∀t∈xs,0<t ∧ t<1) →
    ∀ (f : ℂ→ℂ) (M : ℝ), Differentiable ℂ f →
    (∀ z : ℂ, ‖z‖=1 → ‖f z‖≤M) →
    (∀t∈xs,f (-(t:ℂ))=0 ∧ deriv f (-(t:ℂ))=0) →
    ‖f 0‖≤M*xs.prod^2
  | [],_,_,f,M,hf,bounded,_ => by
    simpa using diskProduct [] (by simp) (by simp) f M hf bounded (by simp)
  | t::xs,nd,range,f,M,hf,bounded,zeros => by
    have own := zeros t (by simp)
    have ht := range t (by simp)
    obtain ⟨g,dg,bg,fg,atg,otherg⟩ := remove_disk_zero ht hf bounded own.1
    obtain ⟨h,dh,bh,gh,_,otherh⟩ := remove_disk_zero ht dg bg (atg own.2)
    obtain ⟨absent,nd'⟩ := List.nodup_cons.mp nd
    have keep (u : ℝ) (hu : u∈xs) : h (-(u:ℂ))=0 ∧ deriv h (-(u:ℂ))=0 := by
      have ne : u≠t := by rintro rfl;exact absent hu
      obtain ⟨a,b⟩ := zeros u (List.mem_cons_of_mem _ hu)
      obtain ⟨c,d⟩ := otherg u ne a b
      exact otherh u ne c d
    have bound := double_disk_product xs nd' (fun u hu => range u (List.mem_cons_of_mem _ hu)) h M dh bh keep
    rw [fg,gh,List.prod_cons]
    nlinarith only [mul_le_mul_of_nonneg_left bound (sq_nonneg t)]

#print axioms double_disk_product
end ResetSpan
