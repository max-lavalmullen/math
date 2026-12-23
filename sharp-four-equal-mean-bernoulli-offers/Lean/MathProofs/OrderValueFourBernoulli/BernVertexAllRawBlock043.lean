import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r011001001110 : BernAllVtxCert := (.splitE (.splitP (.splitQ (.vertex 351534079) (.vertex 343143423)) (.splitQ (.vertex 351534079) (.vertex 343145471))) (.splitP (.splitQ (.vertex 351534079) (.vertex 351532031)) (.splitQ (.vertex 351534079) (.vertex 343145471))))
theorem AllVertexPart_r011001001110 : eq4AllCover ⟨⟨35184372088832,70368744177664⟩,⟨246290604621824,281474976710656⟩,⟨175921860444160,211106232532992⟩,⟨0,35184372088832⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r011001001110 _ (by decide +kernel)
#print axioms AllVertexPart_r011001001110
private def cert_AllVertexPart_r011001001111 : BernAllVtxCert := (.splitE (.splitP (.splitQ (.vertex 485751807) (.vertex 477361151)) .sym) (.splitP (.vertex 477363199) .sym))
theorem AllVertexPart_r011001001111 : eq4AllCover ⟨⟨35184372088832,70368744177664⟩,⟨246290604621824,281474976710656⟩,⟨175921860444160,211106232532992⟩,⟨35184372088832,70368744177664⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r011001001111 _ (by decide +kernel)
#print axioms AllVertexPart_r011001001111
end FourBernoulliIntervals
