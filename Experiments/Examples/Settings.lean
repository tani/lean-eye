import Eye

#eye_config

section
set_option eye.enum.localWeight 1
set_option eye.enum.exprWeight 3
set_option eye.deepening.factor 3
set_option eye.deepening.blockSize 2
example : Type := by eye_enum!
end

section
set_option eye.order.basic ""
set_option eye.discovery false
set_option eye.order.enhanced "grindSuggestions,suggestions,library"
set_option eye.grind.suggestions true
set_option eye.suggestions true
set_option eye.suggestions.limit 16
set_option eye.stats.json true
example (P : Prop) : P → P := by eye
end
