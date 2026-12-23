import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r111000011110 : BernAllVtxCert := (.splitE (.splitP (.splitQ (.vertex 2147483647) (.vertex 3221225471)) (.splitQ (.vertex 3758096383) (.vertex 2684354559))) (.splitP (.splitQ (.vertex 4026531839) (.vertex 2952790015)) (.splitQ (.vertex 3489660927) (.vertex 4294967295))))
theorem AllVertexPart_r111000011110 : eq4AllCover ⟨⟨175921860444160,211106232532992⟩,⟨175921860444160,211106232532992⟩,⟨175921860444160,211106232532992⟩,⟨70368744177664,105553116266496⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r111000011110 _ (by decide +kernel)
#print axioms AllVertexPart_r111000011110
private def cert_AllVertexPart_r111000011111 : BernAllVtxCert := (.splitE (.splitP (.splitQ (.vertex 4294967295) (.vertex 3221225471)) .sym) (.splitP (.vertex 2952790015) .sym))
theorem AllVertexPart_r111000011111 : eq4AllCover ⟨⟨175921860444160,211106232532992⟩,⟨175921860444160,211106232532992⟩,⟨175921860444160,211106232532992⟩,⟨105553116266496,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r111000011111 _ (by decide +kernel)
#print axioms AllVertexPart_r111000011111
end FourBernoulliIntervals
