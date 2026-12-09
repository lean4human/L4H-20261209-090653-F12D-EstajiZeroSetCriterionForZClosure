-- trureturing-ref: 837f9c718ae0607cf45876459311ba4677717d22
import Target
import D5.S3.Arith.PrimeIdeals.EstajiZeroSetCriterion

theorem wishpool_solution : wishpool_target_prop := by
  intro X _ _ _ n m k P Q f _ _ _ _ hQ
  exact D5.S3.Arith.PrimeIdeals.EstajiZeroSetCriterion.zClosure_inf_iInf_span_singleton_eq_iff Q hQ f
